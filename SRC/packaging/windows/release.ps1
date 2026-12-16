<#
leangrep release for Windows x86_64, offline and reproducible.
  powershell -ExecutionPolicy Bypass -File SRC\packaging\windows\release.ps1 -Deps <dir> -Out <dir>
-Deps holds the files that veriapps-build.toml lists for this platform (VeriLib checks their
hashes before it calls this script): Lean for Windows, an embedded Python for the checks, and the
MinGW-w64 and clang headers for the C files, which Lean's own clang compiles. Nothing is
installed: everything is unpacked in -Work, which is wiped first. Needs SOURCE_DATE_EPOCH.
#>
param(
    [Parameter(Mandatory = $true)] [string] $Deps,
    [Parameter(Mandatory = $true)] [string] $Out,
    [string] $Work = 'C:\lgb'   # short: some module paths are long, and Windows stops at 260 characters
)
$ErrorActionPreference = 'Stop'
if (-not $env:SOURCE_DATE_EPOCH) { throw 'SOURCE_DATE_EPOCH must be set' }
$Root = (Resolve-Path (Join-Path $PSScriptRoot '..\..\..')).Path
$Deps = (Resolve-Path $Deps).Path
New-Item -ItemType Directory -Force $Out | Out-Null
$Out = (Resolve-Path $Out).Path
$Output = 'leangrep-windows-x86_64.zip'
$Tar = "$env:SystemRoot\System32\tar.exe"

# Run a program; only its exit status counts (Windows PowerShell makes any stderr line an error).
function Run([string] $Exe) {
    $ErrorActionPreference = 'Continue'
    & $Exe @args 2>&1 | ForEach-Object { "$_" } | Tee-Object -Variable script:Printed | Out-Host
    if ($LASTEXITCODE -ne 0) { throw "$Exe $($args): exit $LASTEXITCODE" }
}
function Dep([string] $Pattern) {
    $hit = @(Get-ChildItem -LiteralPath $Deps | Where-Object { $_.Name -like $Pattern })
    if ($hit.Count -ne 1) { throw "expected one $Pattern in $Deps, found $($hit.Count)" }
    $hit[0].FullName
}
# `rd`, since Remove-Item cannot delete the long paths that test_windows.py makes.
function Clear-Work { if (Test-Path $Work) { & $env:ComSpec /c rd /s /q "\\?\$Work" } }
function New-Dir([string] $Path) { New-Item -ItemType Directory -Force $Path | Out-Null; $Path }

Clear-Work
if (Test-Path $Work) { throw "cannot empty $Work" }
$null = New-Dir $Work

# The tools.
$Lean = New-Dir "$Work\lean"
Run $Tar -xf (Dep 'lean-*-windows.zip') -C $Lean --strip-components=1
$Python = New-Dir "$Work\python"
Run $Tar -xf (Dep 'python-*-embed-amd64.zip') -C $Python
Run (Dep 'msys2-base-*.sfx.exe') -y "-o$Work" | Out-Null   # only for its zstd: Windows' tar has none
$Zstd = "$Work\msys64\usr\bin\zstd.exe"
foreach ($part in @('headers', 'clang64/include'), @('clang', 'clang64/lib/clang')) {
    Run $Zstd -q -d (Dep "mingw-w64-clang-x86_64-$($part[0])-[0-9]*.pkg.tar.zst") -o "$Work\pkg.tar"
    Run $Tar -xf "$Work\pkg.tar" -C $Work $part[1]
    Remove-Item "$Work\pkg.tar"
}

# Nothing else from the machine: the toolchain and Windows itself.
$env:PATH = "$Lean\bin;$Python;$env:SystemRoot\System32;$env:SystemRoot"
$env:TZ = 'UTC'; $env:LC_ALL = 'C'
foreach ($v in 'CC', 'CFLAGS', 'CPATH', 'C_INCLUDE_PATH', 'LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_CC') {
    Remove-Item "env:$v" -ErrorAction SilentlyContinue
}
# The lakefile compiles the C files with `cc`: Lean's clang under that name, told where the headers are.
Copy-Item "$Lean\bin\clang.exe" "$Lean\bin\cc.exe"
$Sys = "$Work\clang64" -replace '\\', '/'
$Builtin = (Get-ChildItem "$Work\clang64\lib\clang").Name
[IO.File]::WriteAllText("$Lean\bin\cc.cfg", "-isystem $Sys/lib/clang/$Builtin/include`n-isystem $Sys/include`n")

# What the build needs of the source, in a short path that is the same for every run.
$Src = New-Dir "$Work\src"
foreach ($d in 'CODE', 'SPEC', 'PROOF', 'c') { Copy-Item -Recurse "$Root\SRC\LEAN\$d" "$(New-Dir "$Src\SRC\LEAN")\$d" }
Copy-Item "$Root\SRC\LEAN\lakefile.lean", "$Root\SRC\LEAN\lake-manifest.json", "$Root\SRC\LEAN\lean-toolchain" "$Src\SRC\LEAN"

# Build CODE, SPEC and PROOF (every proof is checked) and the executable; fail on a sorry.
Set-Location "$Src\SRC\LEAN"
Run lake build
if ($script:Printed -match 'declaration uses .sorry') { throw 'sorry in the build' }
Run lake build leangrep
Run python -X utf8 "$Root\SRC\packaging\check_axioms.py" "$Root\specs.csv" LeangrepProofs PROOF.LeangrepProofs
# The Lean test suites are not run here: they take about an hour (CI runs them on Linux), and many
# of them need POSIX (permissions, FIFOs, names that are not UTF-8).

# Stage and pack; then test the packed program: what is Windows' own (paths, links, names, CRLF).
$Stage = New-Dir "$Work\dist\leangrep"
$null = New-Dir "$Stage\bin"
Copy-Item .lake\build\bin\leangrep.exe "$Stage\bin"
Copy-Item "$Root\LICENSE" $Stage
Copy-Item "$Root\SRC\packaging\README.release.md" "$Stage\README.md"
Copy-Item "$Root\SRC\packaging\windows\WINDOWS.md" $Stage
Run python -X utf8 "$Root\SRC\packaging\pack_zip.py" $Stage "$Out\$Output"
Run $Tar -xf "$Out\$Output" -C (New-Dir "$Work\unpacked")
Run python -X utf8 "$Root\SRC\packaging\windows\test_windows.py" "$Work\unpacked\leangrep\bin\leangrep.exe" (New-Dir "$Work\t")

Set-Location $env:SystemRoot
(Get-FileHash -Algorithm SHA256 "$Out\$Output").Hash.ToLower() + "  $Output"
Clear-Work
