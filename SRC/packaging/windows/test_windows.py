"""What is Windows' own in leangrep, checked on the program itself.
    python test_windows.py <leangrep.exe> <empty work folder>
The searches and their expected output are written out here; nothing is downloaded and no rg is
needed. The expected output is rg.exe 15.2.0's, but for the error texts (leangrep's are the C
library's). Creating symbolic links needs a privilege: without it that one check is reported as
skipped."""
import _winapi, ctypes, json, os, subprocess, sys
from pathlib import Path

EXE, WORK = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
ENV = {k: v for k, v in os.environ.items() if k.upper() not in
       ('RIPGREP_CONFIG_PATH', 'XDG_CONFIG_HOME', 'GIT_CONFIG_GLOBAL', 'GIT_CONFIG_SYSTEM', 'TERM', 'NO_COLOR')}
ENV['USERPROFILE'] = os.path.join(WORK, 'home')
passed, failed, skipped = 0, [], []
sys.stdout.reconfigure(encoding='utf-8', errors='backslashreplace')  # a failure may hold any name


def long(path):
    """The path without the 260-character limit."""
    return '\\\\?\\' + os.path.abspath(path)


def put(path, data):
    os.makedirs(os.path.dirname(long(path)), exist_ok=True)
    with open(long(path), 'wb') as f:
        f.write(data if isinstance(data, bytes) else data.encode())


def run(*args, cwd='tree', stdin=None, env=None):
    given = {'stdin': subprocess.DEVNULL} if stdin is None else {'input': stdin}
    r = subprocess.run([EXE, *args], cwd=os.path.join(WORK, cwd), capture_output=True,
                       env={**ENV, **(env or {})}, **given)
    return r.returncode, r.stdout, r.stderr.decode('utf-8', 'replace')


def check(name, got, code, out, err=''):
    """The exit code, the exact standard output, and a text that standard error holds."""
    global passed
    out = out if isinstance(out, bytes) else out.encode('utf-8', 'surrogatepass')
    if got[0] == code and got[1] == out and (err in got[2] if err else got[2] == ''):
        passed += 1
    else:
        failed.append(f'{name}:\n  expected {code} {out!r} {err!r}\n  got      {got[0]} {got[1]!r} {got[2]!r}')


def hide(path):
    if not ctypes.windll.kernel32.SetFileAttributesW(long(path), 2):
        raise ctypes.WinError()


# ---- the tree ----
os.chdir(WORK)
put('home/.gitconfig', '[core]\n\texcludesFile = ~/global-ignore\n')
put('home/global-ignore', '*.glob\n')
put('tree/a.txt', 'one needle\nother\n')
put('tree/sub/b.txt', 'needle two\n')
put('tree/sub/deep/c.txt', 'x\nneedle three\n')
put('tree/.dot/d.txt', 'needle dot\n')
put('tree/attr.txt', 'needle attribute\n')
put('tree/attrdir/e.txt', 'needle attribute folder\n')
hide('tree/attr.txt')
hide('tree/attrdir')

# ---- paths ----
A, B, C = 'a.txt:one needle\n', 'sub\\b.txt:needle two\n', 'sub\\deep\\c.txt:needle three\n'
S = ('--sort', 'path')
check('the current folder', run('needle', *S, './'), 0, ''.join('./' + x for x in (A, B, C)))
check('no path given', run('needle', '--files-with-matches', *S), 0, 'a.txt\nsub\\b.txt\nsub\\deep\\c.txt\n')
check('a path with \\', run('needle', *S, 'sub\\deep'), 0, C)
check('a path with /', run('needle', *S, 'sub/deep/'), 0, 'sub/deep/c.txt:needle three\n')
check('--files of a path with /', run('--files', *S, 'sub/'), 0, 'sub/b.txt\nsub/deep\\c.txt\n')
check('--path-separator /', run('needle', *S, '--path-separator', '/', '.\\sub'), 0,
      './sub/b.txt:needle two\n./sub/deep/c.txt:needle three\n')
check('..', run('needle', *S, '..\\deep', cwd='tree/sub/deep'), 0, '..\\deep\\c.txt:needle three\n')
full = os.path.join(WORK, 'tree', 'sub')
check('an absolute path', run('needle', *S, full), 0, f'{full}\\b.txt:needle two\n{full}\\deep\\c.txt:needle three\n')
drive = full[:2]
check('a folder of the current drive', run('needle', full[2:] + '\\b.txt', '-H'), 0, f'{full[2:]}\\b.txt:needle two\n')
check('the current folder of a drive', run('needle', *S, drive, cwd='tree/sub/deep'), 0, f'{drive}c.txt:needle three\n')
check('an extended path', run('needle', *S, '\\\\?\\' + full + '\\deep'), 0, f'\\\\?\\{full}\\deep\\c.txt:needle three\n')
check('--files', run('--files', *S), 0, 'a.txt\nsub\\b.txt\nsub\\deep\\c.txt\n')
check('-g with /', run('--files', *S, '-g', '/sub/*.txt'), 0, 'sub\\b.txt\n')
check('-g that excludes', run('--files', *S, '-g', '!deep'), 0, 'a.txt\nsub\\b.txt\n')
check('a * is not expanded', run('needle', '*.txt'), 2, '', '*.txt: No such file or directory (os error 2)')
check('a missing file', run('needle', 'no\\such'), 2, '', 'no\\such: No such file or directory (os error 2)')
r = run('--json', 'needle', 'sub\\b.txt')
check('--json', (r[0], json.loads(r[1].splitlines()[0])['data']['path']['text'].encode(), r[2]), 0, 'sub\\b.txt')
r = run('--json', *S, 'needle', 'sub/')
check('--json of a path with /', (r[0], json.loads(r[1].splitlines()[0])['data']['path']['text'].encode(), r[2]), 0, 'sub/b.txt')
check('NUL', run('needle', 'NUL'), 2, '', 'NUL: ')

# ---- hidden ----
check('--hidden', run('--files', *S, '--hidden'), 0,
      '.dot\\d.txt\na.txt\nattr.txt\nattrdir\\e.txt\nsub\\b.txt\nsub\\deep\\c.txt\n')
check('a hidden file that is named', run('needle', 'attr.txt', '-H'), 0, 'attr.txt:needle attribute\n')

# ---- ignore files, from the folder and from its parents ----
for p in ('keep.txt', 'skip.log', 'x.glob', 'in/keep.txt', 'in/skip.log', 'in/only.txt'):
    put('repo/' + p, 'needle\n')
put('repo/.gitignore', '*.log\r\n/in/only.txt\r\n')
os.mkdir('repo/.git')
check('.gitignore (CRLF) and the global one', run('--files', *S, cwd='repo'), 0, 'in\\keep.txt\nkeep.txt\n')
check('.gitignore of the parent', run('--files', *S, cwd='repo/in'), 0, 'keep.txt\n')
inner = os.path.join(WORK, 'repo', 'in')
check('the same by absolute path', run('--files', *S, inner), 0, inner + '\\keep.txt\n')
put('cwd/.ignore', '*.txt\n')
check("the current folder's rules do not reach another folder", run('--files', *S, inner, cwd='cwd'), 0, inner + '\\keep.txt\n')
put('cwd/rules', 'keep.*\n')
check('--ignore-file', run('--files', *S, '--ignore-file', '..\\cwd\\rules', '.', cwd='repo'), 1, '')
put('cwd/config', '--count\r\n')
check('RIPGREP_CONFIG_PATH', run('needle', 'keep.txt', cwd='repo', env={'RIPGREP_CONFIG_PATH': os.path.join(WORK, 'cwd\\config')}), 0, '1\n')

# ---- text ----
put('text/crlf.txt', b'a needle\r\nb\r\n')
put('text/le.txt', '\ufeffwide needle\r\n'.encode('utf-16-le'))
put('text/be.txt', '\ufeffwide needle\n'.encode('utf-16-be'))
put('text/pats', b'nothing\r\nneedle\r\n')
check('CRLF is kept', run('needle', 'crlf.txt', cwd='text'), 0, 'a needle\r\n')
check('$ before CRLF', run('needle$', 'crlf.txt', cwd='text'), 1, '')
check('$ with --crlf', run('--crlf', '-o', 'needle$', 'crlf.txt', cwd='text'), 0, 'needle\r\n')
check('UTF-16', run('wide', *S, '-g', '?e.txt', '-c', cwd='text'), 0, 'be.txt:1\nle.txt:1\n')
check('-f with CRLF', run('-f', 'pats', 'crlf.txt', cwd='text'), 0, 'a needle\r\n')
check('standard input', run('needle', '-', stdin=b'1\r\nneedle \xff\r\n'), 0, b'needle \xff\r\n')
check('-f -', run('-f', '-', 'a.txt', stdin=b'needle\n'), 0, 'one needle\n')

# ---- names: not ASCII, outside the BMP, a lone surrogate, long ----
name = '\u017elica \u65e5\u672c \U0001f600.txt'
put('names/' + name, 'po\u010detak \u65e5\u672c\n')
put('names/lone\ud800.txt', 'lone needle\n')
put('names/last\U0010ffff.txt', 'last needle\n')
check('an argument and a name that are not ASCII', run('\u010det.* \u65e5', name, '-H', cwd='names'), 0, name + ':po\u010detak \u65e5\u672c\n')
check('a name that is not valid Unicode', run('lone', cwd='names'), 0, 'lone\ufffd.txt:lone needle\n')
check('a name with U+10FFFF', run('last needle', cwd='names'), 0, 'last\U0010ffff.txt:last needle\n')
r = run('--json', 'lone', cwd='names')
check('such a name in --json', (r[0], json.loads(r[1].splitlines()[0])['data']['path']['text'].encode(), r[2]), 0, 'lone\ufffd.txt')
check('-i', run('-i', '-c', 'PO\u010cETAK', name, cwd='names'), 0, '1\n')
deep = '\\'.join(['d' * 100] * 4)
put('names/' + deep + '/long.txt', 'long needle\n')
check('a path over 260 characters', run('needle', '-g', 'long.txt', cwd='names'), 0, f'{deep}\\long.txt:long needle\n')
check('such a path as an argument', run('needle', deep + '\\long.txt', cwd='names'), 0, 'long needle\n')

# ---- links ----
put('links/real/f.txt', 'needle\n')
_winapi.CreateJunction(os.path.abspath('links/real'), os.path.abspath('links/joint'))
check('a junction is not followed', run('--files', *S, cwd='links'), 0, 'real\\f.txt\n')
check('-L follows it', run('--files', *S, '-L', cwd='links'), 0, 'joint\\f.txt\nreal\\f.txt\n')
check('a junction that is named', run('needle', 'joint', cwd='links'), 0, 'joint\\f.txt:needle\n')
_winapi.CreateJunction(os.path.abspath('links'), os.path.abspath('links/real/loop'))
check('-L finds a loop', run('--files', *S, '-L', 'real', cwd='links'), 2, 'real\\f.txt\nreal\\loop\\real\\f.txt\n',
      'File system loop found: real\\loop\\joint points to an ancestor real')
os.rmdir('links/real/loop')
try:
    os.symlink('real\\f.txt', 'links\\s.txt')
    check('a symbolic link to a file', run('--files', *S, cwd='links'), 0, 'real\\f.txt\n')
    check('a symbolic link with -L', run('--files', *S, '-L', cwd='links'), 0, 'joint\\f.txt\nreal\\f.txt\ns.txt\n')
    check('a symbolic link that is named', run('needle', 's.txt', cwd='links'), 0, 'needle\n')
except OSError as e:
    skipped.append(f'symbolic links: {e}')

# ---- the rest ----
h = _winapi.CreateFile(os.path.abspath('tree/a.txt'), _winapi.GENERIC_READ, 0, 0, _winapi.OPEN_EXISTING, 0, 0)
check('a locked file', run('needle', *S), 2, B + C, 'a.txt: Permission denied (os error 13)')
_winapi.CloseHandle(h)
for i, p in enumerate(('new.txt', 'old.txt')):
    put('times/' + p, 'x\n')
    os.utime('times/' + p, (2e9 - i * 1e6, 2e9 - i * 1e6))
check('--sort modified', run('--files', '--sort', 'modified', cwd='times'), 0, 'old.txt\nnew.txt\n')
with open('tree/out.txt', 'wb') as f:
    subprocess.run([EXE, 'needle', *S], cwd='tree', stdin=subprocess.DEVNULL, stdout=f, env=ENV)
check('the file it writes to is not searched', (0, Path('tree/out.txt').read_bytes(), ''), 0, A + B + C)
os.remove('tree/out.txt')
check('--color always', run('--color', 'always', 'two', 'sub\\b.txt'), 0, b'needle \x1b[0m\x1b[1m\x1b[31mtwo\x1b[0m\n')
check('path colour', run('--color', 'always', '-l', 'two', 'sub\\b.txt'), 0, b'\x1b[0m\x1b[36msub\\b.txt\x1b[0m\n')
check('no colour in a pipe', run('--color', 'auto', 'two', 'sub\\b.txt'), 0, 'needle two\n')
put('big/big.txt', b'needle\n' * 200000)
for args, first, code in (['needle', 'big.txt'], 'needle\n', 1), (['--type-list'], 'ada: *', 0):   # rg's exit codes
    p = subprocess.Popen([EXE, *args], cwd='big', stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=ENV)
    got = p.stdout.read(len(first))
    p.stdout.close()
    check('a reader that stops early', (p.wait(60), got, p.stderr.read().decode()), code, first)

for s in skipped:
    print('skipped:', s)
for f in failed:
    print('FAILED', f)
print(f'test_windows: {passed} passed, {len(failed)} failed, {len(skipped)} skipped')
sys.exit(1 if failed else 0)
