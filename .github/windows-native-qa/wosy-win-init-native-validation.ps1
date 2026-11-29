#Requires -Version 5.1
param(
  [Parameter(Mandatory)][string]$Source,
  [Parameter(Mandatory)][string]$GitExe
)
Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'
if ($PSVersionTable.PSEdition -ne 'Desktop' -or $PSVersionTable.PSVersion.Major -ne 5 -or
    [Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') { throw 'Requires native Windows x64 PowerShell 5.1' }
$Source = (Resolve-Path -LiteralPath $Source).ProviderPath
$GitExe = (Resolve-Path -LiteralPath $GitExe).ProviderPath
$expectedTree = '6acb61ce183fcd7b338b85f52ea4a4ab4d36c9a8'
$tree = & $GitExe -C $Source rev-parse 'HEAD^{tree}'
if ($LASTEXITCODE -or $tree -cne $expectedTree) { throw 'Unexpected private source tree' }
$dirty = & $GitExe -C $Source status --porcelain --untracked-files=all
if ($LASTEXITCODE -or $dirty) { throw 'Unexpected edits in private source' }
$installerBlob = & $GitExe -C $Source rev-parse 'HEAD:install.ps1'
if ($LASTEXITCODE -or $installerBlob -cne '32a3657b7c3cdd5725e48ed57c755d5afd85b502') { throw 'Unexpected install.ps1 bytes' }
$userPath = [Environment]::GetEnvironmentVariable('PATH','User')
$processPath = $env:PATH
$original = @{}
$changes = @{
  GIT_CONFIG_NOSYSTEM='1'; GIT_CONFIG_GLOBAL='NUL'; GIT_TERMINAL_PROMPT='0'; GIT_ALLOW_PROTOCOL='file';
  GIT_AUTHOR_NAME='Fixture'; GIT_AUTHOR_EMAIL='fixture@example.invalid';
  GIT_COMMITTER_NAME='Fixture'; GIT_COMMITTER_EMAIL='fixture@example.invalid';
  GIT_AUTHOR_DATE='2000-01-01T00:00:00Z'; GIT_COMMITTER_DATE='2000-01-01T00:00:00Z'
}
$tmp = [IO.Path]::GetFullPath([IO.Path]::GetTempPath())
$root = Join-Path $tmp ('wosy-pq-' + [Guid]::NewGuid().ToString('n').Substring(0,10))
if (Test-Path -LiteralPath $root) { throw 'Scratch already exists' }
[void][IO.Directory]::CreateDirectory($root)
$asset = Join-Path $root 'wosy-windows-x64.zip'
$checksum = "$asset.sha256"
$install = Join-Path $root 'bin'
$wosy = Join-Path $install 'wosy.exe'
$fixtureZipPath = $asset
$fixtureChecksumPath = $checksum
$offlineWebRequest = {
    [CmdletBinding()]
    param([switch]$UseBasicParsing,[string]$Uri,[string]$OutFile)
    $downloadAsset = 'https://github.com/wosyai/lang/releases/latest/download/wosy-windows-x64.zip'
    switch -CaseSensitive ($Uri) {
      $downloadAsset { [IO.File]::Copy($fixtureZipPath, $OutFile); return }
      "$downloadAsset.sha256" { [IO.File]::Copy($fixtureChecksumPath, $OutFile); return }
      default { throw 'Unexpected offline download address' }
    }
}.GetNewClosure()
Set-Item -LiteralPath Function:Invoke-WebRequest -Value $offlineWebRequest
function Git-Checked {
    $result = & $GitExe @args
    if ($LASTEXITCODE) { throw "Fixture Git failed: $($args -join ' ')" }
    $result
}
function Wosy-Checked {
    & $wosy @args
    if ($LASTEXITCODE) { throw "Installed Wosy failed: $($args -join ' ')" }
}
function Test-ExactGitPin([string]$ManifestPath,[string]$LockPath,[string]$Revision) {
    if ($Revision -cnotmatch '\A[0-9a-f]{40}\z') { throw 'Expected exact fixture Git SHA-1' }
    $manifest=[IO.File]::ReadAllText($ManifestPath)
    $lockText=[IO.File]::ReadAllText($LockPath)
    $declaration=[regex]::Match($manifest,'(?m)^\[dependencies\.outer\][ \t]*\r?\n(?<fields>[^\[]*)').Groups['fields'].Value
    $pin=[regex]::Match($lockText,'(?m)^\[packages\.outer\][ \t]*\r?\n(?<fields>[^\[]*)').Groups['fields'].Value
    if ($declaration -cnotmatch '(?m)^git[ \t]*=[ \t]*"\./vendor"[ \t]*\r?$' -or
        $pin -cnotmatch '(?m)^git[ \t]*=[ \t]*"\./vendor"[ \t]*\r?$' -or
        $pin -cnotmatch '(?m)^path[ \t]*=[ \t]*"\."[ \t]*\r?$' -or
        $pin -cnotmatch ('(?m)^rev[ \t]*=[ \t]*"' + [regex]::Escape($Revision) + '"[ \t]*\r?$') -or
        $pin -cnotmatch '(?m)^source_hash[ \t]*=[ \t]*"[0-9a-f]{64}"[ \t]*\r?$') {
        throw 'Expected exact outer Git declaration and lock pin'
    }
}
function Hash($path) { (Get-FileHash -LiteralPath $path).Hash }
function Put($path,$body) { [IO.File]::WriteAllText($path,$body,[Text.UTF8Encoding]::new($false)) }
try {
    $changes.TMP = $root; $changes.TEMP = $root
    foreach ($key in $changes.Keys) {
        $original[$key] = [Environment]::GetEnvironmentVariable($key,'Process')
        [Environment]::SetEnvironmentVariable($key,$changes[$key],'Process')
    }
    $env:PATH = "$(Split-Path -Parent $GitExe);$processPath"
    $linker = (Get-Command lld-link.exe -CommandType Application | Select-Object -First 1).Source
    $version = @(& $linker --version)
    if ($LASTEXITCODE -or $version.Count -ne 1) { throw 'Cannot identify the runner Windows linker' }
    $prefix = (Resolve-Path -LiteralPath $env:LLVM_SYS_181_PREFIX).ProviderPath
    $llvm = Join-Path $prefix 'bin\llvm-config.exe'
    $xml = Join-Path $prefix 'lib\libxml2s.lib'
    if (!(Test-Path -LiteralPath $llvm -PathType Leaf) -or !(Test-Path -LiteralPath $xml -PathType Leaf)) {
        throw 'Pinned LLVM prefix or libxml2s is missing from the child build environment'
    }
    $libraryDir = & $llvm --libdir
    if ($LASTEXITCODE -or [IO.Path]::GetFullPath($libraryDir) -ine (Join-Path $prefix 'lib')) {
        throw 'Pinned LLVM library directory differs from the child prefix'
    }
    Write-Host "Linker $linker ($version); pinned LLVM prefix $prefix; libxml2s $((Get-Item -LiteralPath $xml).Length) bytes"
    $project = Join-Path $root 'project'
    [void][IO.Directory]::CreateDirectory($project)
    $target = Join-Path $root 't'
    $original['WOSY_PRIVATE_WINDOWS_INIT_ROOT'] = $env:WOSY_PRIVATE_WINDOWS_INIT_ROOT
    $original['RUSTC_WRAPPER'] = $env:RUSTC_WRAPPER
    # The preflight must already provide the exact LLVM development inputs and
    # fetch locked crates; no Cargo network or tool setup in this overlay.
    Remove-Item Env:RUSTC_WRAPPER -ErrorAction SilentlyContinue
    $cargoConfig = Join-Path $root 'qualification-cargo.toml'
    Put $cargoConfig ("[build]" + [Environment]::NewLine + 'rustc-wrapper = ""' + [Environment]::NewLine)
    $built = Join-Path $target 'release\wosy.exe'
    $default = Join-Path $root 'default.exe'
    Push-Location -LiteralPath $Source
    try {
        Remove-Item Env:WOSY_PRIVATE_WINDOWS_INIT_ROOT -ErrorAction SilentlyContinue
        Write-Host 'BUILD default baseline (offline)'
        & cargo --config $cargoConfig build --release --locked --offline --target-dir $target -p wosy-cli --bin wosy
        if ($LASTEXITCODE) { throw 'Default build failed' }
        [IO.File]::Copy($built, $default)
        $env:WOSY_PRIVATE_WINDOWS_INIT_ROOT = $project
        Write-Host 'BUILD exact-root qualified binary (offline)'
        & cargo --config $cargoConfig build --release --locked --offline --target-dir $target -p wosy-cli --bin wosy
        if ($LASTEXITCODE) { throw 'Qualified build failed' }
    } finally { Pop-Location }
    $ReleaseExe = $built
    $ReviewedReleaseHash = Hash $ReleaseExe
    if ($ReviewedReleaseHash -eq (Hash $default)) { throw 'Qualified and default build artifacts are identical' }
    Remove-Item Env:WOSY_PRIVATE_WINDOWS_INIT_ROOT -ErrorAction SilentlyContinue
    Write-Host "Built tree $tree; default SHA256 $(Hash $default); qualified SHA256 $ReviewedReleaseHash"
    Add-Type -AssemblyName System.IO.Compression
    Add-Type -AssemblyName System.IO.Compression.FileSystem
    $zip = [IO.Compression.ZipFile]::Open($asset,[IO.Compression.ZipArchiveMode]::Create)
    try { [void][IO.Compression.ZipFileExtensions]::CreateEntryFromFile($zip,$ReleaseExe,'wosy.exe') }
    finally { $zip.Dispose() }
    Put $checksum ((Hash $asset) + [Environment]::NewLine)
    # Extract the tracked blob as bytes; runner core.autocrlf may change checkout bytes.
    $Installer = Join-Path $root 'install.ps1'
    $start = [Diagnostics.ProcessStartInfo]::new($GitExe, 'cat-file blob HEAD:install.ps1')
    $start.WorkingDirectory = $Source
    $start.UseShellExecute = $false
    $start.RedirectStandardOutput = $true
    $process = [Diagnostics.Process]::Start($start)
    try {
        $output = [IO.File]::Open($Installer,[IO.FileMode]::CreateNew)
        try { $process.StandardOutput.BaseStream.CopyTo($output) } finally { $output.Dispose() }
        $process.WaitForExit()
        if ($process.ExitCode) { throw 'Cannot extract exact installer blob' }
    } finally { $process.Dispose() }
    $copiedBlob = & $GitExe hash-object --no-filters -- $Installer
    if ($LASTEXITCODE -or $copiedBlob -cne $installerBlob) { throw 'Exact extracted installer bytes mismatch' }
    & $Installer -InstallDir $install
    if ((Hash $wosy) -ne $ReviewedReleaseHash) { throw 'Installed executable hash mismatch' }
    & $Installer -InstallDir $install
    if ((Hash $wosy) -ne $ReviewedReleaseHash) { throw 'Reinstall changed executable' }
    Put $checksum (('0' * 64) -join '')
    $refused = $false
    try { & $Installer -InstallDir $install }
    catch {
        if ($_.Exception.Message -notlike 'SHA256 mismatch for wosy-windows-x64.zip*') { throw }
        $refused = $true
    }
    if (!$refused -or (Hash $wosy) -ne $ReviewedReleaseHash) { throw 'Checksum check failed to protect installed binary' }
    Wosy-Checked --help | Out-Null

    function Test-Outside($exe, $container) {
        $dir = Join-Path $root ($container + '\outside')
        [void][IO.Directory]::CreateDirectory($dir)
        Push-Location -LiteralPath $dir
        try {
            # Windows PowerShell 5.1 decorates redirected native stderr with the
            # executable's basename. Capture its two native streams directly.
            $start = [Diagnostics.ProcessStartInfo]::new($exe, 'init')
            $start.WorkingDirectory = $dir
            $start.UseShellExecute = $false
            $start.RedirectStandardOutput = $true
            $start.RedirectStandardError = $true
            $process = [Diagnostics.Process]::Start($start)
            try {
                $stdout = $process.StandardOutput.ReadToEndAsync()
                $stderr = $process.StandardError.ReadToEndAsync()
                if (!$process.WaitForExit(15000)) {
                    $process.Kill()
                    $process.WaitForExit()
                    throw 'Off-root init exceeded 15 seconds'
                }
                $status = $process.ExitCode
                $outText = $stdout.GetAwaiter().GetResult()
                $errText = $stderr.GetAwaiter().GetResult()
            } finally { $process.Dispose() }
            $message = ($outText+"`0"+$errText).Replace($dir,'<project>')
            $message = $message -replace '\.wosy-init-[0-9a-f-]{36}', '<recovery>'
            $stock = @('src/main.w','scripts/build-native.ps1','scripts/run-native.ps1','scripts/build-wasm.ps1',
                'scripts/run-wasmtime.ps1','scripts/run-program.ps1','scripts/start.ll',
                '.gitignore','wosy.lock','wosy.meta.json','wosy.toml')
            $hashes = @($stock | ForEach-Object {
                if (Test-Path -LiteralPath $_ -PathType Leaf) { Hash $_ } else { 'absent' }
            })
            return "$status|${message}|$($hashes -join ',')"
        } finally { Pop-Location }
    }
    $baseline = Test-Outside $default 'control'
    $outside = Test-Outside $wosy 'other'
    if ($baseline -cne $outside) { throw 'Private executable changed init behavior outside its qualified root' }
    Write-Host 'INSTALL and off-root default equivalence PASS'
    Push-Location -LiteralPath $project
    try {
        Wosy-Checked init
        if (Get-ChildItem -LiteralPath $project -Force | Where-Object Name -like '.wosy-init-*') {
            throw 'Successful init left staging or control entries'
        }
        $manifestBefore = Hash 'wosy.toml'
        $lockBefore = Hash 'wosy.lock'
        $oldError = $ErrorActionPreference
        try {
            $ErrorActionPreference = 'Continue'
            & $wosy init 2> (Join-Path $root 'incumbent.err') | Out-Null
            $incumbentCode = $LASTEXITCODE
        } finally { $ErrorActionPreference = $oldError }
        if (!$incumbentCode -or (Hash 'wosy.toml') -ne $manifestBefore -or (Hash 'wosy.lock') -ne $lockBefore) {
            throw 'Init overwrote or admitted existing scaffold'
        }
        Write-Host 'Qualified init and incumbent refusal PASS'
        Wosy-Checked build
        Wosy-Checked run
        $repo = Join-Path $project 'vendor'
        [void][IO.Directory]::CreateDirectory((Join-Path $repo 'src'))
        Put (Join-Path $repo 'wosy.toml') "[package]`nname = `"outer`"`nsource_root = `"src`"`n"
        $unit = "%%start`ni32(i32) answer = fn(value) { value + 1 };`n%%end`n"
        Put (Join-Path $repo 'src\library.w') $unit
        Git-Checked init --quiet --template= --object-format=sha1 --initial-branch=fixture $repo
        Git-Checked -C $repo -c core.autocrlf=false add -- wosy.toml src/library.w
        Git-Checked -C $repo -c commit.gpgsign=false commit --quiet -m 'Fixture one'
        $first = Git-Checked -C $repo rev-parse HEAD
        Wosy-Checked dep add ./vendor --path .
        $lock = Join-Path $project 'wosy.lock'
        Test-ExactGitPin (Join-Path $project 'wosy.toml') $lock $first
        Wosy-Checked dep sync
        $live = Join-Path $project 'deps\outer\src\library.w'
        if ((Hash $live) -ne (Hash (Join-Path $repo 'src\library.w'))) { throw 'First installed body mismatch' }
        $before = Hash $lock
        Wosy-Checked dep sync
        if ((Hash $lock) -ne $before) { throw 'No-op sync changed lock' }
        Put (Join-Path $repo 'src\library.w') ($unit.Replace('value + 1','value + 2'))
        Git-Checked -C $repo -c core.autocrlf=false add -- src/library.w
        Git-Checked -C $repo -c commit.gpgsign=false commit --quiet -m 'Fixture two'
        $second = Git-Checked -C $repo rev-parse HEAD
        Wosy-Checked dep update
        Wosy-Checked dep sync
        Test-ExactGitPin (Join-Path $project 'wosy.toml') $lock $second
        if ($first -eq $second -or
            (Hash $live) -ne (Hash (Join-Path $repo 'src\library.w'))) { throw 'Exact successor did not install' }
        Put (Join-Path $project 'src\main.w') "%%start`nlib = namespace outer `"library.w`";`ni32 answer = lib.answer(40);`n%%end`n"
        Wosy-Checked build
        Wosy-Checked run
    } finally { Pop-Location }
} finally {
    $env:PATH = $processPath
    foreach ($key in $original.Keys) { [Environment]::SetEnvironmentVariable($key,$original[$key],'Process') }
    if ((Split-Path -Parent $root).TrimEnd('\') -cne $tmp.TrimEnd('\') -or
        (Split-Path -Leaf $root) -cnotmatch '^wosy-pq-[0-9a-f]{10}$' -or
        ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Cleanup path failed custody check' }
    Remove-Item -LiteralPath $root -Recurse -Force
    if (Test-Path -LiteralPath $root) { throw 'Owned scratch cleanup failed' }
    if ([Environment]::GetEnvironmentVariable('PATH','User') -cne $userPath -or $env:PATH -cne $processPath) {
        throw 'PATH not preserved'
    }
}
'Native x64 offline ZIP/install/reinstall/checksum and exact local Git add/sync/update/build/run PASS'
