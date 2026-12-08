$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
if ($env:RUNNER_ENVIRONMENT -cne 'github-hosted' -or
    [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') { throw 'Expected GitHub-hosted Windows x64' }
$exact = '9c10f1237f46e56a30e10159a32bd691eae78cf0'
Set-Location (Join-Path $env:GITHUB_WORKSPACE 'exact')
if ((git rev-parse HEAD) -cne $exact -or (git status --porcelain --untracked-files=all)) { throw 'Git checkout differs from exact source' }

function Run-Native([string]$Program, [string[]]$Arguments) {
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) { throw "$Program failed ($LASTEXITCODE)" }
}

$scratch = Join-Path $env:RUNNER_TEMP ('wosy-dev2-' + [Guid]::NewGuid().ToString('N').Substring(0,8))
[void][IO.Directory]::CreateDirectory($scratch)
if ([IO.DriveInfo]::new([IO.Path]::GetPathRoot($scratch)).AvailableFreeSpace -lt 12GB) { throw 'Less than 12 GiB runner space' }
$vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio/Installer/vswhere.exe'
$vs = & $vswhere -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath | Select-Object -First 1
if (-not $vs) { throw 'Hosted runner has no Visual Studio x64 compiler' }
Import-Module (Join-Path $vs 'Common7/Tools/Microsoft.VisualStudio.DevShell.dll')
Enter-VsDevShell -VsInstallPath $vs -SkipAutomaticLocation -DevCmdArguments '-arch=x64 -host_arch=x64'
if (-not $env:LIB) { throw 'Windows SDK/MSVC inputs not configured' }

function Fetch-Verified([string]$Uri, [string]$Path, [string]$Hash) {
    if ($Hash -notmatch '^[0-9a-fA-F]{64}$') { throw 'Expected an official SHA-256' }
    Run-Native 'curl.exe' @('--disable','-fLsS','--proto','=https','--proto-redir','=https','--max-time','360','--output',$Path,$Uri)
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $Path).Hash -ine $Hash) { throw "Unexpected archive SHA-256: $Path" }
}

$llvmId = 'clang+llvm-18.1.8-x86_64-pc-windows-msvc'
$llvmArchive = Join-Path $scratch "$llvmId.tar.xz"
Fetch-Verified 'https://github.com/llvm/llvm-project/releases/download/llvmorg-18.1.8/clang%2Bllvm-18.1.8-x86_64-pc-windows-msvc.tar.xz' $llvmArchive '22c5907db053026cc2a8ff96d21c0f642a90d24d66c23c6d28ee7b1d572b82e8'
Run-Native 'tar.exe' @('-xf',$llvmArchive,'-C',$scratch,"$llvmId/bin","$llvmId/include","$llvmId/lib")
Remove-Item -LiteralPath $llvmArchive
$llvm = Join-Path $scratch $llvmId
$llvmLib = Join-Path $llvm 'lib'
$llvmBin = Join-Path $llvm 'bin'
if ((& (Join-Path $llvmBin 'llvm-config.exe') --version) -cne '18.1.8') { throw 'LLVM version differs' }
# The official LLVM 18.1.8 static MSVC distribution omits libxml2s.
# Rebuild the same version with release producer options, in runner scratch.
if (-not (Test-Path -LiteralPath (Join-Path $llvmLib 'libxml2s.lib'))) {
    $xmlArchive = Join-Path $scratch 'libxml2.tar.xz'
    Fetch-Verified 'https://download.gnome.org/sources/libxml2/2.9/libxml2-2.9.12.tar.xz' $xmlArchive '28a92f6ab1f311acf5e478564c49088ef0ac77090d9c719bbc5d518f1fe62eb9'
    Run-Native 'tar.exe' @('-xf',$xmlArchive,'-C',$scratch)
    $xml = Join-Path $scratch 'libxml2-2.9.12'
    $template = Join-Path $xml 'include/libxml/xmlwin32version.h.in'
    Fetch-Verified 'https://raw.githubusercontent.com/GNOME/libxml2/b48e77cf4f6fa0792c5f4b639707a2b0675e461b/include/libxml/xmlwin32version.h.in' $template '82bf46b7e4883aa5736ce868432b75add5475443bdf5278cfbf0c69aa3b9feb7'
    $off = 'C14N CATALOG DEBUG DOCB FTP HTML HTTP ICONV ICU ISO8859X LEGACY LZMA MEM_DEBUG MODULES PATTERN PROGRAMS PUSH PYTHON READER REGEXPS RUN_DEBUG SAX1 SCHEMAS SCHEMATRON TESTS THREAD_ALLOC VALID WRITER XINCLUDE XPATH XPTR ZLIB' -split ' '
    $flags = @($off | ForEach-Object { "-DLIBXML2_WITH_${_}=OFF" }) + @('OUTPUT','THREADS','TREE' | ForEach-Object { "-DLIBXML2_WITH_${_}=ON" })
    $xmlBuild = Join-Path $scratch 'xml-build'
    $xmlInstall = Join-Path $scratch 'xml-install'
    Run-Native 'cmake.exe' (@('-S',$xml,'-B',$xmlBuild,'-G','Ninja','-DCMAKE_BUILD_TYPE=Release',"-DCMAKE_INSTALL_PREFIX=$xmlInstall",'-DCMAKE_C_COMPILER=cl.exe','-DBUILD_SHARED_LIBS=OFF','-DCMAKE_POLICY_VERSION_MINIMUM=3.5') + $flags)
    Run-Native 'cmake.exe' @('--build',$xmlBuild,'--target','install','--parallel','2')
    Copy-Item -LiteralPath (Join-Path $xmlInstall 'lib/libxml2s.lib') -Destination $llvmLib
}

# Wasmtime is used only for the WASI run. Resolve a versioned asset's digest
# from the official project's release metadata, not from an install script.
$tag = 'v48.0.2'
$wasmtimeName = 'wasmtime-v48.0.2-x86_64-windows.zip'
$release = Invoke-RestMethod -Uri "https://api.github.com/repos/bytecodealliance/wasmtime/releases/tags/$tag"
$wasmtimeAsset = @($release.assets | Where-Object name -CEQ $wasmtimeName)
$expectedUrl = "https://github.com/bytecodealliance/wasmtime/releases/download/$tag/$wasmtimeName"
if ($wasmtimeAsset.Count -ne 1 -or $wasmtimeAsset[0].browser_download_url -cne $expectedUrl -or
    $wasmtimeAsset[0].digest -notmatch '^sha256:([0-9a-fA-F]{64})$') { throw 'Official pinned Wasmtime asset/digest missing' }
$wasmtimeArchive = Join-Path $scratch $wasmtimeName
Fetch-Verified $expectedUrl $wasmtimeArchive $Matches[1]
Expand-Archive -LiteralPath $wasmtimeArchive -DestinationPath $scratch
$wasmtimeDir = Join-Path $scratch 'wasmtime-v48.0.2-x86_64-windows'
if (!(Test-Path -LiteralPath (Join-Path $wasmtimeDir 'wasmtime.exe'))) { throw 'Wasmtime executable missing' }

$env:LLVM_SYS_181_PREFIX = $llvm
$env:PATH = "$llvmBin;$wasmtimeDir;$env:PATH"
$env:RUSTC_WRAPPER = ''
$env:RUSTFLAGS = "-L native=$llvmLib"
$env:CARGO_BUILD_JOBS = '2'
$env:CARGO_TARGET_DIR = Join-Path $scratch 'target'
Run-Native 'rustc.exe' @('--version')
Run-Native 'wasmtime.exe' @('--version')
Run-Native 'cargo.exe' @('fetch','--locked','--target','x86_64-pc-windows-msvc')
Run-Native 'cargo.exe' @('build','--release','--locked','--offline','-p','wosy-cli')
if (git status --porcelain --untracked-files=all) { throw 'Exact checkout was modified' }
$binary = Join-Path $env:CARGO_TARGET_DIR 'release/wosy.exe'
$installer = Join-Path (Get-Location).Path 'install.ps1'
$assetDir = Join-Path $scratch 'assets'
$installedDir = Join-Path $scratch 'installed'
[void][IO.Directory]::CreateDirectory($assetDir)
$archive = Join-Path $assetDir 'wosy-windows-x64.zip'
Compress-Archive -LiteralPath $binary -DestinationPath $archive
$checksum = "$archive.sha256"
[IO.File]::WriteAllText($checksum, (Get-FileHash -LiteralPath $archive -Algorithm SHA256).Hash)
$env:WOSY_OFFLINE_INSTALL_ASSETS = $assetDir
function Invoke-WebRequest {
    param([switch]$UseBasicParsing, [string]$Uri, [string]$OutFile)
    switch -CaseSensitive ($Uri) {
        'https://github.com/wosyai/lang/releases/latest/download/wosy-windows-x64.zip' { $name = 'wosy-windows-x64.zip' }
        'https://github.com/wosyai/lang/releases/latest/download/wosy-windows-x64.zip.sha256' { $name = 'wosy-windows-x64.zip.sha256' }
        default { throw "Unexpected installer fixture URL: $Uri" }
    }
    Copy-Item -LiteralPath (Join-Path $env:WOSY_OFFLINE_INSTALL_ASSETS $name) -Destination $OutFile
}
$wosy = Join-Path $installedDir 'wosy.exe'
$binaryHash = (Get-FileHash -LiteralPath $binary -Algorithm SHA256).Hash
& $installer -InstallDir $installedDir
if ((Get-FileHash -LiteralPath $wosy -Algorithm SHA256).Hash -cne $binaryHash) { throw 'Installed binary bytes changed' }
& $installer -InstallDir $installedDir
[IO.File]::WriteAllText($checksum, ('0' * 64))
$refused = $false
try { & $installer -InstallDir $installedDir } catch {
    if ($_.Exception.Message -notmatch 'SHA256 mismatch') { throw }
    $refused = $true
}
if (!$refused -or (Get-FileHash -LiteralPath $wosy -Algorithm SHA256).Hash -cne $binaryHash) { throw 'Checksum guard changed the installation' }
Write-Host 'PASS offline release-shape install, reinstall and checksum refusal'

$stock = Join-Path $scratch 'stock_app'
[void][IO.Directory]::CreateDirectory($stock)
Set-Location $stock
$systemPs = Join-Path $env:SystemRoot 'System32/WindowsPowerShell/v1.0'
$env:PATH = "$llvmBin;$wasmtimeDir;$systemPs;$env:SystemRoot/System32;$env:SystemRoot"
if (Get-Command python.exe -ErrorAction SilentlyContinue) { throw 'Expected no Python in stock scaffold PATH' }
Run-Native $wosy @('init')
Run-Native $wosy @('parse')
foreach ($profile in @('dev','wasm')) {
    Run-Native $wosy @('build','app','--profile',$profile)
    Run-Native $wosy @('run','app','--profile',$profile)
    Write-Host "PASS installed stock init/parse/build/run profile=$profile on exact $exact"
}
