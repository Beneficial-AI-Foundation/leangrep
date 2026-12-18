/*
 * c/leangrep_os_windows.c: the Windows side of Leangrep.Os.IO, built instead of c/leangrep_os.c
 * there (lakefile.lean). Same functions, same results (the layouts are in that file's header),
 * over the wide Win32 API, plus the two functions only Windows needs, at the end.
 *
 * Paths. A path is Windows' own, as in rg: an argument as it was typed, with `\` where the walker
 * joins a name (`Os.IO.join`); the matchers (globs, ignore rules) take a copy with `/`
 * (`Os.IO.slashed`). Here both separators are accepted, and `realpath` returns `/`. The bytes are WTF-8: UTF-8, with a lone surrogate (which an NTFS
 * name may hold) as its three bytes, so every name can be listed and opened again.
 * Every path becomes absolute with the `\\?\` prefix, so MAX_PATH does not limit it. A network
 * path's resolved form is `?:/server/share/...` (`?` cannot be in a name), so that its parents
 * end the way a drive's do.
 *
 * Links. A reparse point whose tag is a name surrogate (a symbolic link or a junction) is a
 * symlink, as in Rust's standard library; any other reparse point is the file or directory it
 * stands for. The inode is the file index and the device the volume serial number (`same_file`).
 */
#define WIN32_LEAN_AND_MEAN
#include <lean/lean.h>

#include <corecrt_startup.h>
#include <errno.h>
#include <fcntl.h>
#include <io.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>

/* The `errno` of a Win32 error (the C runtime's own table is not exported). */
static int errno_of(DWORD e) {
    switch (e) {
    case ERROR_FILE_NOT_FOUND: case ERROR_PATH_NOT_FOUND: case ERROR_INVALID_DRIVE:
    case ERROR_INVALID_NAME: case ERROR_BAD_PATHNAME: case ERROR_BAD_NETPATH:
    case ERROR_BAD_NET_NAME: case ERROR_NOT_READY:
        return ENOENT;
    case ERROR_ACCESS_DENIED: case ERROR_SHARING_VIOLATION: case ERROR_LOCK_VIOLATION:
    case ERROR_NETWORK_ACCESS_DENIED: case ERROR_CANT_ACCESS_FILE:
        return EACCES;
    case ERROR_DIRECTORY: return ENOTDIR;
    case ERROR_TOO_MANY_OPEN_FILES: return EMFILE;
    case ERROR_NOT_ENOUGH_MEMORY: case ERROR_OUTOFMEMORY: return ENOMEM;
    case ERROR_FILENAME_EXCED_RANGE: return ENAMETOOLONG;
    case ERROR_CANT_RESOLVE_FILENAME: return ELOOP;
    case ERROR_INVALID_HANDLE: return EBADF;
    case ERROR_INVALID_PARAMETER: return EINVAL;
    default: return EIO;
    }
}

/* The IO error `err` for the path `path`. */
static lean_obj_res path_error(b_lean_obj_arg path, int err) {
    lean_object *name = lean_mk_string_from_bytes((const char *)lean_sarray_cptr(path), lean_sarray_size(path));
    lean_object *e = lean_decode_io_error(err, name);
    lean_dec(name);
    return lean_io_result_mk_error(e);
}

static lean_obj_res fd_error(int err) {
    return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
}

/* A growing byte buffer; `oom` is set once and nothing is written after it. */
struct buf {
    uint8_t *p;
    size_t len, cap;
    int oom;
};

static void put(struct buf *b, uint8_t c) {
    if (b->oom) return;
    if (b->len == b->cap) {
        size_t cap = b->cap ? b->cap * 2 : 4096;
        uint8_t *q = realloc(b->p, cap);
        if (q == NULL) {
            b->oom = 1;
            return;
        }
        b->p = q;
        b->cap = cap;
    }
    b->p[b->len++] = c;
}

/* The buffer as a ByteArray (or ENOMEM), freed. */
static lean_obj_res buf_result(struct buf *b) {
    if (b->oom) {
        free(b->p);
        return fd_error(ENOMEM);
    }
    lean_object *r = lean_alloc_sarray(1, b->len, b->len);
    if (b->len != 0) memcpy(lean_sarray_cptr(r), b->p, b->len);
    free(b->p);
    return lean_io_result_mk_ok(r);
}

/* UTF-16 to WTF-8. */
static void put_wide(struct buf *b, const wchar_t *w) {
    for (; *w; w++) {
        uint32_t c = *w;
        if (c >= 0xD800 && c < 0xDC00 && w[1] >= 0xDC00 && w[1] < 0xE000)
            c = 0x10000 + ((c - 0xD800) << 10) + (*++w - 0xDC00);
        if (c < 0x80) {
            put(b, (uint8_t)c);
            continue;
        }
        if (c < 0x800) {
            put(b, (uint8_t)(0xC0 | c >> 6));
        } else {
            if (c < 0x10000) {
                put(b, (uint8_t)(0xE0 | c >> 12));
            } else {
                put(b, (uint8_t)(0xF0 | c >> 18));
                put(b, (uint8_t)(0x80 | (c >> 12 & 0x3F)));
            }
            put(b, (uint8_t)(0x80 | (c >> 6 & 0x3F)));
        }
        put(b, (uint8_t)(0x80 | (c & 0x3F)));
    }
}

/* WTF-8 to UTF-16, with room for `extra` more units, or NULL with `errno` set: EINVAL for a NUL
 * (as in leangrep_os.c) and for bytes that are not WTF-8, which no Windows name can be. */
static wchar_t *to_wide(const uint8_t *p, size_t n, size_t extra) {
    wchar_t *w = malloc((n + extra + 1) * sizeof *w); /* a unit never takes less than one byte */
    if (w == NULL) {
        errno = ENOMEM;
        return NULL;
    }
    size_t i = 0, k = 0;
    while (i < n) {
        uint32_t c = p[i++];
        int more = c < 0x80 ? 0 : c >= 0xC2 && c < 0xE0 ? 1 : c >= 0xE0 && c < 0xF0 ? 2 : c >= 0xF0 && c < 0xF5 ? 3 : -1;
        uint32_t least = more == 2 ? 0x800 : more == 3 ? 0x10000 : 0;
        if (c == 0 || more < 0 || (size_t)more > n - i) goto bad;
        if (more > 0) c &= 0x3F >> more;
        for (; more > 0; more--) {
            if ((p[i] & 0xC0) != 0x80) goto bad;
            c = c << 6 | (p[i++] & 0x3F);
        }
        if (c < least || c > 0x10FFFF) goto bad;
        if (c >= 0x10000) {
            w[k++] = (wchar_t)(0xD800 + ((c - 0x10000) >> 10));
            w[k++] = (wchar_t)(0xDC00 + ((c - 0x10000) & 0x3FF));
        } else {
            w[k++] = (wchar_t)c;
        }
    }
    w[k] = 0;
    return w;
bad:
    free(w);
    errno = EINVAL;
    return NULL;
}

/* The path for the Win32 calls (see the header), or NULL with `errno` set. */
static wchar_t *win_path(b_lean_obj_arg path) {
    const uint8_t *p = lean_sarray_cptr(path);
    size_t n = lean_sarray_size(path);
    if (n == 0) {
        errno = ENOENT;
        return NULL;
    }
    wchar_t *w = to_wide(p, n, 8);
    if (w == NULL) return NULL;
    for (wchar_t *q = w; *q; q++)
        if (*q == L'/') *q = L'\\';
    if (w[0] == L'?' && w[1] == L':') { /* a resolved network path */
        const wchar_t *share = w[2] == L'\\' ? wcschr(w + 3, L'\\') : NULL;
        if (share == NULL || share[1] == 0) { /* above the share: not a directory */
            free(w);
            errno = ENOENT;
            return NULL;
        }
        memmove(w + 7, w + 2, (wcslen(w + 2) + 1) * sizeof *w);
        memcpy(w, L"\\\\?\\UNC", 7 * sizeof *w);
        return w;
    }
    if (wcsncmp(w, L"\\\\?\\", 4) == 0 || wcsncmp(w, L"\\\\.\\", 4) == 0) return w;
    DWORD need = GetFullPathNameW(w, 0, NULL, NULL);
    wchar_t *full = need == 0 ? NULL : malloc((need + 8) * sizeof *full);
    if (full == NULL) {
        errno = need == 0 ? errno_of(GetLastError()) : ENOMEM;
        free(w);
        return NULL;
    }
    wchar_t *at = full + 8; /* the prefix goes before it */
    DWORD got = GetFullPathNameW(w, need, at, NULL);
    free(w);
    if (got == 0 || got >= need) {
        free(full);
        errno = ENOENT;
        return NULL;
    }
    const wchar_t *prefix = L"\\\\?\\";
    if (wcsncmp(at, L"\\\\.\\", 4) == 0) prefix = L""; /* a device, such as NUL */
    else if (wcsncmp(at, L"\\\\", 2) == 0) {
        prefix = L"\\\\?\\UNC";
        at++;
    }
    size_t k = wcslen(prefix);
    memmove(full + k, at, (wcslen(at) + 1) * sizeof *full);
    memcpy(full, prefix, k * sizeof *full);
    return full;
}

/* `CreateFileW` on an existing file, shared with everyone: a handle, or INVALID_HANDLE_VALUE with
 * `errno` set. */
static HANDLE open_existing(b_lean_obj_arg path, DWORD access, DWORD flags) {
    wchar_t *w = win_path(path);
    if (w == NULL) return INVALID_HANDLE_VALUE;
    HANDLE h = CreateFileW(w, access, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL,
                           OPEN_EXISTING, flags, NULL);
    if (h == INVALID_HANDLE_VALUE) errno = errno_of(GetLastError());
    free(w);
    return h;
}

/* A read-only binary descriptor of `path`, or -1 with `errno` set. A directory is EACCES. */
static int open_fd(b_lean_obj_arg path) {
    HANDLE h = open_existing(path, GENERIC_READ, FILE_ATTRIBUTE_NORMAL);
    if (h == INVALID_HANDLE_VALUE) return -1;
    int fd = _open_osfhandle((intptr_t)h, _O_RDONLY | _O_BINARY | _O_NOINHERIT);
    if (fd < 0) {
        CloseHandle(h);
        errno = EMFILE;
    }
    return fd;
}

LEAN_EXPORT lean_obj_res leangrep_os_open(b_lean_obj_arg path) {
    int fd = open_fd(path);
    if (fd < 0) return path_error(path, errno);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res leangrep_os_close(uint32_t fd) {
    _close((int)fd);
    return lean_io_result_mk_ok(lean_box(0));
}

static int is_link(DWORD attributes, DWORD tag) {
    return (attributes & FILE_ATTRIBUTE_REPARSE_POINT) && IsReparseTagNameSurrogate(tag);
}

static void put64(struct buf *b, uint64_t v) {
    for (int i = 0; i < 8; i++) put(b, (uint8_t)(v >> (8 * i)));
}

/* A FILETIME (100 ns since 1601) as seconds since 1970 and nanoseconds. */
static void put_time(struct buf *b, FILETIME t) {
    uint64_t v = (uint64_t)t.dwHighDateTime << 32 | t.dwLowDateTime;
    put64(b, (uint64_t)((int64_t)(v / 10000000) - 11644473600));
    put64(b, v % 10000000 * 100);
}

/* The nine words of leangrep_os.c for an open handle, then a tenth: the hidden attribute. */
static lean_obj_res stat_handle(HANDLE h) {
    BY_HANDLE_FILE_INFORMATION i = {0};
    FILE_ATTRIBUTE_TAG_INFO t = {0};
    uint64_t kind = 3; /* a console, a pipe, NUL */
    if (GetFileType(h) == FILE_TYPE_DISK) {
        if (!GetFileInformationByHandle(h, &i)) return NULL;
        if (i.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)
            GetFileInformationByHandleEx(h, FileAttributeTagInfo, &t, sizeof t);
        kind = is_link(i.dwFileAttributes, t.ReparseTag) ? 2
               : i.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 0 : 1;
    }
    struct buf b = {0};
    put_time(&b, i.ftLastAccessTime);
    put_time(&b, i.ftLastWriteTime);
    put64(&b, (uint64_t)i.nFileSizeHigh << 32 | i.nFileSizeLow);
    put64(&b, i.nNumberOfLinks);
    put64(&b, kind);
    put64(&b, i.dwVolumeSerialNumber);
    put64(&b, (uint64_t)i.nFileIndexHigh << 32 | i.nFileIndexLow);
    put64(&b, (i.dwFileAttributes & FILE_ATTRIBUTE_HIDDEN) != 0);
    return buf_result(&b);
}

LEAN_EXPORT lean_obj_res leangrep_os_stat(b_lean_obj_arg path, uint8_t follow) {
    HANDLE h = open_existing(path, FILE_READ_ATTRIBUTES,
                             FILE_FLAG_BACKUP_SEMANTICS | (follow ? 0 : FILE_FLAG_OPEN_REPARSE_POINT));
    if (h == INVALID_HANDLE_VALUE) return path_error(path, errno);
    /* A device such as NUL has no file information: Rust's `metadata` fails on it (ERROR_INVALID_FUNCTION),
     * and so rg's search of it. Only a descriptor (`fd_stat`) may be a console or a pipe. */
    if (GetFileType(h) != FILE_TYPE_DISK) {
        CloseHandle(h);
        return path_error(path, errno_of(ERROR_INVALID_FUNCTION));
    }
    lean_obj_res r = stat_handle(h);
    if (r == NULL) r = path_error(path, errno_of(GetLastError()));
    CloseHandle(h);
    return r;
}

LEAN_EXPORT lean_obj_res leangrep_os_fd_stat(uint32_t fd) {
    HANDLE h = (HANDLE)_get_osfhandle((int)fd);
    lean_obj_res r = h == INVALID_HANDLE_VALUE ? NULL : stat_handle(h);
    return r == NULL ? fd_error(EBADF) : r;
}

LEAN_EXPORT lean_obj_res leangrep_os_realpath(b_lean_obj_arg path) {
    HANDLE h = open_existing(path, FILE_READ_ATTRIBUTES, FILE_FLAG_BACKUP_SEMANTICS);
    if (h == INVALID_HANDLE_VALUE) return path_error(path, errno);
    DWORD need = GetFinalPathNameByHandleW(h, NULL, 0, VOLUME_NAME_DOS);
    wchar_t *w = need == 0 ? NULL : malloc((need + 1) * sizeof *w);
    DWORD got = w == NULL ? 0 : GetFinalPathNameByHandleW(h, w, need + 1, VOLUME_NAME_DOS);
    int err = got == 0 ? errno_of(GetLastError()) : 0;
    CloseHandle(h);
    if (got == 0 || got > need) {
        free(w);
        return path_error(path, err ? err : EIO);
    }
    for (wchar_t *q = w; *q; q++)
        if (*q == L'\\') *q = L'/';
    const wchar_t *r = w; /* //?/C:/... or //?/UNC/server/share/... */
    struct buf b = {0};
    if (wcsncmp(r, L"//?/UNC/", 8) == 0) {
        put(&b, '?');
        put(&b, ':');
        r += 7;
    } else if (wcsncmp(r, L"//?/", 4) == 0) r += 4;
    put_wide(&b, r);
    free(w);
    return buf_result(&b);
}

/* The kinds come with the listing, so 4 (unknown) is never written. */
LEAN_EXPORT lean_obj_res leangrep_os_read_dir(b_lean_obj_arg path) {
    wchar_t *w = win_path(path);
    if (w == NULL) return path_error(path, errno);
    size_t n = wcslen(w);
    wchar_t *pattern = realloc(w, (n + 3) * sizeof *w);
    if (pattern == NULL) {
        free(w);
        return path_error(path, ENOMEM);
    }
    if (pattern[n - 1] != L'\\') pattern[n++] = L'\\';
    pattern[n++] = L'*';
    pattern[n] = 0;
    WIN32_FIND_DATAW e;
    HANDLE d = FindFirstFileExW(pattern, FindExInfoBasic, &e, FindExSearchNameMatch, NULL,
                                FIND_FIRST_EX_LARGE_FETCH);
    DWORD err = d == INVALID_HANDLE_VALUE ? GetLastError() : 0;
    free(pattern);
    struct buf b = {0};
    if (err == ERROR_FILE_NOT_FOUND) return buf_result(&b); /* an empty drive has no `.` either */
    if (err != 0) return path_error(path, errno_of(err));
    do {
        if (wcscmp(e.cFileName, L".") == 0 || wcscmp(e.cFileName, L"..") == 0) continue;
        put(&b, is_link(e.dwFileAttributes, e.dwReserved0) ? 2
                : e.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY ? 0 : 1);
        put_wide(&b, e.cFileName);
        put(&b, 0);
    } while (FindNextFileW(d, &e));
    err = GetLastError();
    FindClose(d);
    if (err != ERROR_NO_MORE_FILES) {
        free(b.p);
        return path_error(path, errno_of(err));
    }
    return buf_result(&b);
}

/* 1 a file, 5 a pipe (or a socket: Windows has one type for both), 3 a console or NUL. */
LEAN_EXPORT lean_obj_res leangrep_os_fd_kind(uint32_t fd) {
    HANDLE h = (HANDLE)_get_osfhandle((int)fd);
    DWORD t = h == INVALID_HANDLE_VALUE ? FILE_TYPE_UNKNOWN : GetFileType(h);
    if (t == FILE_TYPE_UNKNOWN) return fd_error(EBADF);
    return lean_io_result_mk_ok(lean_box_uint32(t == FILE_TYPE_DISK ? 1 : t == FILE_TYPE_PIPE ? 5 : 3));
}

LEAN_EXPORT lean_obj_res leangrep_os_read(uint32_t fd, size_t n) {
    lean_object *r = lean_alloc_sarray(1, 0, n);
    int k = _read((int)fd, lean_sarray_cptr(r), n > INT32_MAX ? INT32_MAX : (unsigned)n);
    if (k < 0) {
        int err = errno == EINVAL ? EIO : errno; /* EINVAL is a closed stdout: Cli.isBrokenPipe */
        lean_dec(r);
        return fd_error(err);
    }
    lean_sarray_set_size(r, (size_t)k);
    return lean_io_result_mk_ok(r);
}

/* ---- Windows only (Lean's own `open` takes neither a long path nor a lone surrogate, and there
 * is no /proc) ---- */

/* Make `handle`, an open Lean file handle, read the file `path` from now on. (A Lean handle is a
 * `FILE *`; there is no public way to make one from a descriptor.) */
LEAN_EXPORT lean_obj_res leangrep_os_reopen(b_lean_obj_arg handle, b_lean_obj_arg path) {
    int fd = open_fd(path);
    if (fd < 0) return path_error(path, errno);
    int rc = _dup2(fd, _fileno((FILE *)lean_get_external_data(handle)));
    int err = errno;
    _close(fd);
    if (rc != 0) return path_error(path, err);
    return lean_io_result_mk_ok(lean_box(0));
}

/* What /proc/self/cmdline (`environment` = 0) or /proc/self/environ holds on Linux: the arguments,
 * program name first, or the NAME=value entries, each followed by a NUL. The names are written in
 * upper case, since Windows does not tell `Path` from `PATH`.
 * The arguments are split by the C runtime's rules and `*` is not expanded (as in rg). */
LEAN_EXPORT lean_obj_res leangrep_os_process_text(uint8_t environment) {
    struct buf b = {0};
    if (environment) {
        wchar_t *block = GetEnvironmentStringsW();
        if (block == NULL) return fd_error(ENOMEM);
        for (wchar_t *e = block; *e; e += wcslen(e) + 1) {
            if (*e == L'=') continue; /* `=C:=C:\dir`: cmd's own */
            for (wchar_t *q = e; *q && *q != L'='; q++)
                if (*q >= L'a' && *q <= L'z') *q -= 32;
            put_wide(&b, e);
            put(&b, 0);
        }
        FreeEnvironmentStringsW(block);
        return buf_result(&b);
    }
    if (_configure_wide_argv(_crt_argv_unexpanded_arguments) != 0) return fd_error(ENOMEM);
    for (int i = 0; i < *__p___argc(); i++) {
        put_wide(&b, __wargv[i]);
        put(&b, 0);
    }
    return buf_result(&b);
}

/* Let a Windows console that stdout writes to obey the colour escape sequences. */
LEAN_EXPORT lean_obj_res leangrep_os_enable_ansi(void) {
    HANDLE h = (HANDLE)_get_osfhandle(1);
    DWORD mode;
    if (h != INVALID_HANDLE_VALUE && GetConsoleMode(h, &mode))
        SetConsoleMode(h, mode | ENABLE_VIRTUAL_TERMINAL_PROCESSING);
    return lean_io_result_mk_ok(lean_box(0));
}

/* leangrep_os.c's `fcntl(F_GETFD)`, which Windows has not; `Os.IO.isClosedFd` asks
 * `leangrep_os_fd_kind` there instead. */
LEAN_EXPORT lean_obj_res leangrep_os_fd_cloexec(uint32_t fd) {
    (void)fd;
    return fd_error(ENOSYS);
}
