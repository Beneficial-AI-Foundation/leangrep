/*
 * c/leangrep_os.c: the C side of Leangrep.Os.IO (DECISIONS.md A-18, PLAN.md P11.15b).
 *
 * Lean v4.35.0 decodes the names that `readDir` returns lossily and takes every path as a
 * `String`, so a file whose name is not UTF-8 can be neither listed nor opened by it (D-028).
 * These functions take and return paths as byte strings (`ByteArray`) and are the only C in
 * the port. Each one is one libc call and its error handling; the Lean module builds the
 * values, so that no Lean object layout is written here (`Metadata`, `SystemTime`).
 *
 * The functions follow the runtime's own IO externs: v4.35.0 passes no world token (checked
 * in the C that Lean emits for `lean_io_metadata`), a borrowed argument (`@&`) is not freed
 * here, and a failure is `lean_decode_io_error(errno, file name)`, the way `io.cpp` builds
 * it. The file name in the message is the path with U+FFFD for bytes that are not UTF-8
 * (stderr text is not compared, D-015).
 *
 * Results that hold several values are one `ByteArray` of fixed layout:
 *   stat:     nine 8-byte little-endian words: atime sec (signed), atime nsec, mtime sec
 *             (signed), mtime nsec, size, number of links, kind (0 dir, 1 file, 2 symlink,
 *             3 other), device, inode (P12R.4);
 *   read_dir: for each entry, in readdir order, `.` and `..` left out: one kind byte (as
 *             above, or 4 when the file system leaves `d_type` unknown), the name's bytes, a
 *             NUL. Lean resolves a 4 with `lstat` of the entry, so that an entry whose `lstat`
 *             fails is an error of that entry (walkdir's `DirEntry::from_entry`), not of the
 *             listing, and the error is a Lean `IO.Error` that needs no layout written here.
 *
 * `leangrep_os_read` is, with `close`, the one that takes a descriptor instead of a path: one
 * `read(2)` of standard input or of a descriptor `open` made, which returns what the pipe holds
 * (P12R.2a, P12R.2d). Lean's handle
 * reads go through `fread`, which waits for the whole count or the end of the input.
 * `leangrep_os_fd_kind` is `fstat` of a descriptor, for `is_readable_stdin` (P12R.2b).
 */
#define _GNU_SOURCE
#include <lean/lean.h>

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* macOS names the `struct stat` timestamps `st_atimespec` and `st_mtimespec` (not portable
 * build support: the port targets Linux, D-014; this only lets it compile on macOS). */
#ifdef __APPLE__
#define st_atim st_atimespec
#define st_mtim st_mtimespec
#endif

/* The IO error `err` for the path `p` (`n` bytes). */
static lean_obj_res io_error(int err, const uint8_t *p, size_t n) {
    lean_object *name = lean_mk_string_from_bytes((const char *)p, n);
    lean_object *e = lean_decode_io_error(err, name);
    lean_dec(name);
    return lean_io_result_mk_error(e);
}

/* The path as a NUL-terminated copy, or NULL with `errno` set. A NUL inside the path would
 * silently cut it short and open another file, so it is EINVAL (Rust: InvalidInput). */
static char *c_path(b_lean_obj_arg path) {
    size_t n = lean_sarray_size(path);
    const uint8_t *p = lean_sarray_cptr(path);
    if (memchr(p, 0, n) != NULL) {
        errno = EINVAL;
        return NULL;
    }
    char *c = malloc(n + 1);
    if (c == NULL) return NULL; /* errno is ENOMEM */
    memcpy(c, p, n);
    c[n] = 0;
    return c;
}

#define PATH_ERROR(path, err) io_error((err), lean_sarray_cptr(path), lean_sarray_size(path))

static lean_obj_res bytes_result(const uint8_t *data, size_t n) {
    lean_object *r = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(r), data, n);
    return lean_io_result_mk_ok(r);
}

static uint8_t kind_of_mode(mode_t m) {
    if (S_ISDIR(m)) return 0;
    if (S_ISREG(m)) return 1;
    if (S_ISLNK(m)) return 2;
    return 3;
}

/* `open(path, O_RDONLY | O_CLOEXEC)`: the descriptor. Lean opens it as /proc/self/fd/N and
 * `leangrep_os_close` then closes it. */
LEAN_EXPORT lean_obj_res leangrep_os_open(b_lean_obj_arg path) {
    char *c = c_path(path);
    if (c == NULL) return PATH_ERROR(path, errno);
    int fd;
    do {
        fd = open(c, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    int err = errno;
    free(c);
    if (fd < 0) return PATH_ERROR(path, err);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res leangrep_os_close(uint32_t fd) {
    close((int)fd); /* ponytail: close's error is dropped, as Rust's File drop does */
    return lean_io_result_mk_ok(lean_box(0));
}

static void put64(uint8_t *out, uint64_t v) {
    for (int i = 0; i < 8; i++) out[i] = (uint8_t)(v >> (8 * i));
}

/* The nine words of a `struct stat`: the seven above, then the device and the inode number
 * (P12R.4: Rust's `Handle`, which `same_file` compares by device and inode). */
static lean_obj_res stat_result(const struct stat *st) {
    uint8_t out[9 * 8];
    put64(out + 0, (uint64_t)(int64_t)st->st_atim.tv_sec);
    put64(out + 8, (uint64_t)st->st_atim.tv_nsec);
    put64(out + 16, (uint64_t)(int64_t)st->st_mtim.tv_sec);
    put64(out + 24, (uint64_t)st->st_mtim.tv_nsec);
    put64(out + 32, (uint64_t)st->st_size);
    put64(out + 40, (uint64_t)st->st_nlink);
    put64(out + 48, kind_of_mode(st->st_mode));
    put64(out + 56, (uint64_t)st->st_dev);
    put64(out + 64, (uint64_t)st->st_ino);
    return bytes_result(out, sizeof out);
}

/* `stat` (follow != 0) or `lstat`: the nine words above. */
LEAN_EXPORT lean_obj_res leangrep_os_stat(b_lean_obj_arg path, uint8_t follow) {
    char *c = c_path(path);
    if (c == NULL) return PATH_ERROR(path, errno);
    struct stat st;
    int rc = follow ? stat(c, &st) : lstat(c, &st);
    int err = errno;
    free(c);
    if (rc != 0) return PATH_ERROR(path, err);
    return stat_result(&st);
}

/* `fstat` of `fd`: the nine words (P12R.4: `stdout_handle`). */
LEAN_EXPORT lean_obj_res leangrep_os_fd_stat(uint32_t fd) {
    struct stat st;
    if (fstat((int)fd, &st) != 0) return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
    return stat_result(&st);
}

/* `realpath`: the bytes of the resolved path. */
LEAN_EXPORT lean_obj_res leangrep_os_realpath(b_lean_obj_arg path) {
    char *c = c_path(path);
    if (c == NULL) return PATH_ERROR(path, errno);
    char *r = realpath(c, NULL);
    int err = errno;
    free(c);
    if (r == NULL) return PATH_ERROR(path, err);
    lean_obj_res res = bytes_result((const uint8_t *)r, strlen(r));
    free(r);
    return res;
}

/* The entries of a directory, as described above. The kind is `d_type`; 4 when the file system
 * leaves it unknown (walkdir's `DirEntry::file_type` then `lstat`s the entry: Lean does). */
LEAN_EXPORT lean_obj_res leangrep_os_read_dir(b_lean_obj_arg path) {
    char *c = c_path(path);
    if (c == NULL) return PATH_ERROR(path, errno);
    DIR *d = opendir(c);
    int err = errno;
    free(c);
    if (d == NULL) return PATH_ERROR(path, err);
    size_t cap = 4096, len = 0;
    uint8_t *buf = malloc(cap);
    if (buf == NULL) {
        closedir(d);
        return PATH_ERROR(path, ENOMEM);
    }
    err = 0;
    for (;;) {
        errno = 0;
        struct dirent *e = readdir(d);
        if (e == NULL) {
            err = errno; /* 0 at the end of the directory */
            break;
        }
        const char *name = e->d_name;
        if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) continue;
        uint8_t kind;
        switch (e->d_type) {
        case DT_DIR: kind = 0; break;
        case DT_REG: kind = 1; break;
        case DT_LNK: kind = 2; break;
        case DT_UNKNOWN: kind = 4; break;
        default: kind = 3; break;
        }
        size_t nlen = strlen(name);
        if (len + nlen + 2 > cap) {
            while (len + nlen + 2 > cap) cap *= 2;
            uint8_t *bigger = realloc(buf, cap);
            if (bigger == NULL) {
                err = ENOMEM;
                goto done;
            }
            buf = bigger;
        }
        buf[len++] = kind;
        memcpy(buf + len, name, nlen);
        len += nlen;
        buf[len++] = 0;
    }
done:
    closedir(d);
    if (err != 0) {
        free(buf);
        return PATH_ERROR(path, err);
    }
    lean_obj_res res = bytes_result(buf, len);
    free(buf);
    return res;
}

/* `fstat` of `fd`: its file type as one number, 0 directory, 1 regular file, 3 any other kind
 * (a terminal, `/dev/null`), 5 FIFO, 6 socket (P12R.2b: `is_readable_stdin`). */
LEAN_EXPORT lean_obj_res leangrep_os_fd_kind(uint32_t fd) {
    struct stat st;
    if (fstat((int)fd, &st) != 0) {
        int err = errno;
        static const uint8_t name[] = "<stdin>";
        return io_error(err, name, sizeof name - 1);
    }
    uint32_t k = S_ISFIFO(st.st_mode) ? 5 : S_ISSOCK(st.st_mode) ? 6 : kind_of_mode(st.st_mode);
    return lean_io_result_mk_ok(lean_box_uint32(k));
}

/* Whether `fd` is close-on-exec (`fcntl(F_GETFD)`), or EBADF when nothing is open there. An
 * inherited descriptor never is (exec would have closed it); what the runtime opens on a standard
 * descriptor that was closed at start always is (`Cli.closedAtStart`). */
LEAN_EXPORT lean_obj_res leangrep_os_fd_cloexec(uint32_t fd) {
    int flags = fcntl((int)fd, F_GETFD);
    if (flags < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
    return lean_io_result_mk_ok(lean_box((flags & FD_CLOEXEC) != 0));
}

/* One `read(2)` of at most `n` bytes from `fd`, retried when interrupted: what the descriptor
 * has now, or no bytes at the end of the input (Rust's `Read::read` on a `File`). */
LEAN_EXPORT lean_obj_res leangrep_os_read(uint32_t fd, size_t n) {
    lean_object *r = lean_alloc_sarray(1, 0, n);
    ssize_t k;
    do {
        k = read((int)fd, lean_sarray_cptr(r), n);
    } while (k < 0 && errno == EINTR);
    if (k < 0) {
        int err = errno;
        lean_dec(r);
        /* no file name: `read` is used on stdin and on any descriptor `leangrep_os_open` made */
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    lean_sarray_set_size(r, (size_t)k);
    return lean_io_result_mk_ok(r);
}

/* The three functions only Windows needs (c/leangrep_os_windows.c); never called elsewhere. */
static lean_obj_res windows_only(void) {
    return lean_io_result_mk_error(lean_decode_io_error(ENOSYS, NULL));
}
LEAN_EXPORT lean_obj_res leangrep_os_reopen(b_lean_obj_arg handle, b_lean_obj_arg path) {
    (void)handle, (void)path;
    return windows_only();
}
LEAN_EXPORT lean_obj_res leangrep_os_process_text(uint8_t environment) {
    (void)environment;
    return windows_only();
}
LEAN_EXPORT lean_obj_res leangrep_os_enable_ansi(void) { return windows_only(); }
