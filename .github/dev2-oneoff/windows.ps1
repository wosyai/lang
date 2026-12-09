param(
    [Parameter(Mandatory)]
    [ValidateSet('preflight','llvm-download','llvm-extract','xml-fetch','xml-extract','xml-build','wasmtime','fetch','build','install','smoke-native','smoke-wasi','git-dependency','git-https')]
    [string] $Phase
)

$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue'
if ($env:RUNNER_ENVIRONMENT -cne 'github-hosted' -or
    [System.Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') { throw 'Expected GitHub-hosted Windows x64' }
$exact = '82d2b80f16ca52916952460deed96424a813aaf4'
Set-Location (Join-Path $env:GITHUB_WORKSPACE 'exact')
Write-Host "BEGIN $Phase source=$exact on GitHub-hosted Windows x64"
if ((git rev-parse HEAD) -cne $exact -or (git status --porcelain --untracked-files=all)) { throw 'Git checkout differs from exact source' }

function Run-Native([string]$Program, [string[]]$Arguments) {
    Write-Host ("Running {0} {1}" -f $Program, ($Arguments -join " "))
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) { throw "$Program failed ($LASTEXITCODE)" }
}

$scratch = Join-Path $env:RUNNER_TEMP "wosy-dev2-$env:GITHUB_RUN_ID-$env:GITHUB_RUN_ATTEMPT"
$llvmId = 'clang+llvm-18.1.8-x86_64-pc-windows-msvc'
$llvm = Join-Path $scratch $llvmId
$llvmBin = Join-Path $llvm 'bin'
$llvmLib = Join-Path $llvm 'lib'
$wasmtimeDir = Join-Path $scratch 'wasmtime-v48.0.2-x86_64-windows'
$stock = Join-Path $scratch 'stock_app'
$installedDir = Join-Path $scratch 'installed'
$wosy = Join-Path $installedDir 'wosy.exe'
$env:CARGO_TARGET_DIR = Join-Path $scratch 'target'

function Use-Msvc {
    Write-Host 'Selecting registered x64 MSVC/SDK'
    $vswhere = Join-Path ${env:ProgramFiles(x86)} 'Microsoft Visual Studio/Installer/vswhere.exe'
    $vs = & $vswhere -latest -products '*' -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath | Select-Object -First 1
    if (-not $vs) { throw 'Hosted runner has no Visual Studio x64 compiler' }
    Import-Module (Join-Path $vs 'Common7/Tools/Microsoft.VisualStudio.DevShell.dll')
    Enter-VsDevShell -VsInstallPath $vs -SkipAutomaticLocation -DevCmdArguments '-arch=x64 -host_arch=x64'
    if (-not $env:LIB) { throw 'Windows SDK/MSVC inputs not configured' }
    Write-Host 'Selected x64 MSVC/SDK'
}

function Fetch-Verified([string]$Uri, [string]$Path, [string]$Hash) {
    if ($Hash -notmatch '^[0-9a-fA-F]{64}$') { throw 'Expected an official SHA-256' }
    Run-Native 'curl.exe' @('--disable','-fLsS','--proto','=https','--proto-redir','=https','--max-time','360','--output',$Path,$Uri)
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $Path).Hash -ine $Hash) { throw "Unexpected archive SHA-256: $Path" }
}

function Expand-VerifiedXzTar([string]$xzArchive, [string]$destination, [string[]]$members = @()) {
    # Stream XZ with the runner's preinstalled 7-Zip. Windows BSD tar now
    # receives an uncompressed tar byte stream, with no extra archive on disk.
    $sevenZip = Join-Path $env:ProgramFiles '7-Zip/7z.exe'
    if (!(Test-Path -LiteralPath $sevenZip -PathType Leaf)) { throw 'Hosted runner 7-Zip executable not found' }
    $decoder = [Diagnostics.ProcessStartInfo]::new()
    $decoder.FileName = $sevenZip
    $decoder.UseShellExecute = $false
    $decoder.RedirectStandardOutput = $true
    foreach ($arg in @('e','-txz','-so','-bd','-y',$xzArchive)) { $decoder.ArgumentList.Add($arg) }
    $extractor = [Diagnostics.ProcessStartInfo]::new()
    $extractor.FileName = "$env:SystemRoot/System32/tar.exe"
    $extractor.UseShellExecute = $false
    $extractor.RedirectStandardInput = $true
    foreach ($arg in (@('-xf','-','-C',$destination) + $members)) {
        $extractor.ArgumentList.Add($arg)
    }
    Write-Host 'Starting runner 7-Zip XZ decoder and streaming tar extractor'
    $consumer = [Diagnostics.Process]::Start($extractor)
    $producer = $null
    try {
        $producer = [Diagnostics.Process]::Start($decoder)
        $inputBytes = $consumer.StandardInput.BaseStream
        try {
            $producer.StandardOutput.BaseStream.CopyTo($inputBytes, 1048576)
        } finally {
            $inputBytes.Dispose()
        }
        $producer.WaitForExit()
        $consumer.WaitForExit()
        if ($producer.ExitCode -ne 0 -or $consumer.ExitCode -ne 0) {
            throw "XZ tar extraction failed (7-Zip=$($producer.ExitCode); tar=$($consumer.ExitCode))"
        }
    } finally {
        if ($null -ne $producer) {
            if (!$producer.HasExited) { $producer.Kill($true) }
            $producer.Dispose()
        }
        if (!$consumer.HasExited) { $consumer.Kill($true) }
        $consumer.Dispose()
    }
}

switch ($Phase) {
    'preflight' {
        [void][IO.Directory]::CreateDirectory($scratch)
        if ([IO.DriveInfo]::new([IO.Path]::GetPathRoot($scratch)).AvailableFreeSpace -lt 12GB) { throw 'Less than 12 GiB runner space' }
        Write-Host "Expected source: $exact / runner $env:ImageVersion"
        Run-Native 'tar.exe' @('--version')
        Run-Native 'rustc.exe' @('--version')
    }

    'llvm-download' {
        $llvmArchive = Join-Path $scratch "$llvmId.tar.xz"
        Fetch-Verified 'https://github.com/llvm/llvm-project/releases/download/llvmorg-18.1.8/clang%2Bllvm-18.1.8-x86_64-pc-windows-msvc.tar.xz' $llvmArchive '22c5907db053026cc2a8ff96d21c0f642a90d24d66c23c6d28ee7b1d572b82e8'
        Write-Host "LLVM archive verified: $((Get-Item -LiteralPath $llvmArchive).Length) bytes"
    }

    'llvm-extract' {
        $llvmArchive = Join-Path $scratch "$llvmId.tar.xz"
        $size = (Get-Item -LiteralPath $llvmArchive).Length
        $clock = [Diagnostics.Stopwatch]::StartNew()
        Write-Host "Extracting verified LLVM archive: $size bytes"
        Expand-VerifiedXzTar $llvmArchive $scratch @("$llvmId/bin","$llvmId/include","$llvmId/lib")
        Write-Host "LLVM archive extracted in $([math]::Round($clock.Elapsed.TotalSeconds, 2)) s"
        Remove-Item -LiteralPath $llvmArchive
        if ((& (Join-Path $llvmBin 'llvm-config.exe') --version) -cne '18.1.8') { throw 'LLVM version differs' }
        if (!(Test-Path -LiteralPath (Join-Path $llvmBin 'wasm-ld.exe'))) { throw 'LLVM archive has no wasm-ld' }
    }

    'xml-fetch' {
        if (Test-Path -LiteralPath (Join-Path $llvmLib 'libxml2s.lib')) { Write-Host 'LLVM already bundles static XML'; break }
        $xmlArchive = Join-Path $scratch 'libxml2.tar.xz'
        Fetch-Verified 'https://download.gnome.org/sources/libxml2/2.9/libxml2-2.9.12.tar.xz' $xmlArchive '28a92f6ab1f311acf5e478564c49088ef0ac77090d9c719bbc5d518f1fe62eb9'
        Write-Host 'libxml2 source archive downloaded and verified'
    }

    'xml-extract' {
        if (Test-Path -LiteralPath (Join-Path $llvmLib 'libxml2s.lib')) { break }
        Expand-VerifiedXzTar (Join-Path $scratch 'libxml2.tar.xz') $scratch
        $xml = Join-Path $scratch 'libxml2-2.9.12'
        $template = Join-Path $xml 'include/libxml/xmlwin32version.h.in'
        Fetch-Verified 'https://raw.githubusercontent.com/GNOME/libxml2/b48e77cf4f6fa0792c5f4b639707a2b0675e461b/include/libxml/xmlwin32version.h.in' $template '82bf46b7e4883aa5736ce868432b75add5475443bdf5278cfbf0c69aa3b9feb7'
        Write-Host 'libxml2 sources and Windows header template verified'
    }

    'xml-build' {
        if (Test-Path -LiteralPath (Join-Path $llvmLib 'libxml2s.lib')) { break }
        Use-Msvc
        $xml = Join-Path $scratch 'libxml2-2.9.12'
        $off = 'C14N CATALOG DEBUG DOCB FTP HTML HTTP ICONV ICU ISO8859X LEGACY LZMA MEM_DEBUG MODULES PATTERN PROGRAMS PUSH PYTHON READER REGEXPS RUN_DEBUG SAX1 SCHEMAS SCHEMATRON TESTS THREAD_ALLOC VALID WRITER XINCLUDE XPATH XPTR ZLIB' -split ' '
        $flags = @($off | ForEach-Object { "-DLIBXML2_WITH_${_}=OFF" }) + @('OUTPUT','THREADS','TREE' | ForEach-Object { "-DLIBXML2_WITH_${_}=ON" })
        $xmlBuild = Join-Path $scratch 'xml-build'
        $xmlInstall = Join-Path $scratch 'xml-install'
        Run-Native 'cmake.exe' (@('-S',$xml,'-B',$xmlBuild,'-G','Ninja','-DCMAKE_BUILD_TYPE=Release',"-DCMAKE_INSTALL_PREFIX=$xmlInstall",'-DCMAKE_C_COMPILER=cl.exe','-DBUILD_SHARED_LIBS=OFF','-DCMAKE_POLICY_VERSION_MINIMUM=3.5') + $flags)
        Run-Native 'cmake.exe' @('--build',$xmlBuild,'--target','install','--parallel','2')
        Copy-Item -LiteralPath (Join-Path $xmlInstall 'lib/libxml2s.lib') -Destination $llvmLib
        Write-Host 'Static libxml2 installed for LLVM'
    }

    'wasmtime' {
        $tag = 'v48.0.2'
        $wasmtimeName = 'wasmtime-v48.0.2-x86_64-windows.zip'
        $wasmtimeArchive = Join-Path $scratch $wasmtimeName
        Fetch-Verified "https://github.com/bytecodealliance/wasmtime/releases/download/$tag/$wasmtimeName" $wasmtimeArchive 'a2e7fadc4f54387c3b0ac371ab984113999f7ce824332eb67201526dfbff2bfe'
        Expand-Archive -LiteralPath $wasmtimeArchive -DestinationPath $scratch
        if (!(Test-Path -LiteralPath (Join-Path $wasmtimeDir 'wasmtime.exe'))) { throw 'Wasmtime executable missing' }
    }

    'fetch' {
        # Cargo probes rustc during fetch, through the compiler wrapper if inherited.
        $env:RUSTC_WRAPPER = ''
        $env:RUSTC_WORKSPACE_WRAPPER = ''
        Run-Native 'cargo.exe' @('fetch','--locked','--target','x86_64-pc-windows-msvc')
    }

    'build' {
        Use-Msvc
        $env:LLVM_SYS_181_PREFIX = $llvm
        $env:PATH = "$llvmBin;$wasmtimeDir;$env:PATH"
        $env:RUSTC_WRAPPER = ''
        $env:RUSTC_WORKSPACE_WRAPPER = ''
        $env:RUSTFLAGS = "-L native=$llvmLib"
        $env:CARGO_BUILD_JOBS = '2'
        Run-Native 'rustc.exe' @('--version')
        Run-Native 'wasmtime.exe' @('--version')
        Run-Native 'cargo.exe' @('build','--release','--locked','--offline','-p','wosy-cli')
        Run-Native 'cargo.exe' @('test','--release','--locked','--offline','-p','wosy-project','--lib','packages::init::windows::tests::')
        Run-Native 'cargo.exe' @('test','--release','--locked','--offline','-p','wosy-project','--lib','windows_private_rename_target_adopts_and_retires_exact_directory')
        Run-Native 'cargo.exe' @('test','--release','--locked','--offline','-p','wosy-project','--lib','windows_detached_remote_accepts_only_anonymous_https_repository_urls')
        Run-Native 'cargo.exe' @('test','--release','--locked','--offline','-p','wosy-project','--lib','windows_staging_fetches_locked_git_and_holds_owned_checkout_until_last_reader')
        if (git status --porcelain --untracked-files=all) { throw 'Exact checkout was modified' }
    }

    'install' {
        $binary = Join-Path $env:CARGO_TARGET_DIR 'release/wosy.exe'
        $installer = Join-Path (Get-Location).Path 'install.ps1'
        $assetDir = Join-Path $scratch 'assets'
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
    }

    { $_ -in 'smoke-native','smoke-wasi' } {
        if ($Phase -eq 'smoke-native') { [void][IO.Directory]::CreateDirectory($stock) }
        Set-Location $stock
        $systemPs = Join-Path $env:SystemRoot 'System32/WindowsPowerShell/v1.0'
        $isolatedPath = @($llvmBin, $wasmtimeDir, $systemPs, (Join-Path $env:SystemRoot 'System32'))
        if ($Phase -eq 'smoke-native') {
            Use-Msvc
            $isolatedPath += Split-Path -Parent (Get-Command cl.exe -ErrorAction Stop).Source
            $profile = 'dev'
        } else { $profile = 'wasm' }
        # Do not add the Windows root: the system-wide Python launcher may
        # be installed there even when no Python path is inherited.
        $env:PATH = $isolatedPath -join ';'
        foreach ($python in 'python.exe','python3.exe','py.exe') {
            $found = Get-Command $python -CommandType Application -ErrorAction SilentlyContinue
            if ($found) { throw "Expected no Python in stock scaffold PATH; found $($found.Source)" }
        }
        Write-Host 'No Python or Python launcher in controlled stock PATH'
        if ($Phase -eq 'smoke-native') {
            if (Get-Command git.exe -CommandType Application -ErrorAction SilentlyContinue) { throw 'Unexpected Git in offline init PATH' }
            Run-Native $wosy @('init')
            foreach ($required in 'deps/std/wosy.toml','deps/.wosy-pins/std','wosy.lock') {
                if (!(Test-Path -LiteralPath $required -PathType Leaf)) { throw "Offline init missing $required" }
            }
            $shipped = Join-Path $env:GITHUB_WORKSPACE 'exact/stdlib/src/bootstrap.w'
            if ((Get-FileHash 'deps/std/src/bootstrap.w').Hash -cne (Get-FileHash $shipped).Hash) { throw 'Seed differs from exact checkout' }
            Run-Native $wosy @('dep','sync')
            Run-Native $wosy @('parse')
        }
        Run-Native $wosy @('build','app','--profile',$profile)
        Run-Native $wosy @('run','app','--profile',$profile)
        Write-Host "PASS installed stock init/parse/build/run profile=$profile on exact $exact"
    }
    'git-dependency' {
        $consumer = Join-Path $scratch 'git_consumer'
        $upstream = Join-Path $consumer 'git_upstream'
        $package = Join-Path $upstream 'packages/lib'
        [void][IO.Directory]::CreateDirectory($consumer)
        [void][IO.Directory]::CreateDirectory((Join-Path $package 'src'))
        $env:GIT_CONFIG_GLOBAL = Join-Path $scratch 'git-fixture-config'
        [IO.File]::WriteAllText($env:GIT_CONFIG_GLOBAL, '')
        $env:GIT_CONFIG_NOSYSTEM = '1'
        $env:GIT_AUTHOR_NAME = $env:GIT_COMMITTER_NAME = 'WOSY dependency fixture'
        $env:GIT_AUTHOR_EMAIL = $env:GIT_COMMITTER_EMAIL = 'fixture@example.invalid'
        Set-Location $upstream
        Run-Native git.exe @('init','--quiet','--template=')
        [IO.File]::WriteAllText((Join-Path $package 'wosy.toml'), "[package]`nname = `"lib`"`nsource_root = `"src`"`n")
        $file = Join-Path $package 'src/library.w'
        $expected = "%%start`nu8 value = 7;`n%%end`n"
        [IO.File]::WriteAllText($file, $expected)
        [IO.File]::WriteAllText((Join-Path $upstream 'outside.txt'), 'outside the selected package')
        Run-Native git.exe @('add','.')
        Run-Native git.exe @('-c','commit.gpgSign=false','commit','--quiet','-m','initial package')
        $pinned = & git.exe rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $pinned -cnotmatch '^[0-9a-f]{40}$') { throw 'Initial fixture revision absent' }

        Set-Location $consumer
        Run-Native $wosy @('init')
        Run-Native $wosy @('dep','add','./git_upstream','--path','packages/lib/wosy.toml')
        $lock = Join-Path $consumer 'wosy.lock'
        if (!(Test-Path -LiteralPath 'deps/std/src/bootstrap.w' -PathType Leaf) -or (Test-Path -LiteralPath 'deps/lib')) { throw 'dep add changed seeded std or materialized lib prematurely' }
        if (![IO.File]::ReadAllText($lock).Contains($pinned)) { throw 'Git package revision not locked' }
        $lockHash = (Get-FileHash -LiteralPath $lock -Algorithm SHA256).Hash

        Set-Location $upstream
        [IO.File]::WriteAllText($file, "%%start`nu8 value = 9;`n%%end`n")
        Run-Native git.exe @('add','.')
        Run-Native git.exe @('-c','commit.gpgSign=false','commit','--quiet','-m','advance upstream HEAD')
        Set-Location $consumer
        Run-Native $wosy @('dep','sync')
        Run-Native $wosy @('dep','sync')
        if ([IO.File]::ReadAllText((Join-Path $consumer 'deps/lib/src/library.w')) -cne $expected) { throw 'Sync did not install the exact locked source' }
        if (Test-Path -LiteralPath (Join-Path $consumer 'deps/lib/outside.txt')) { throw 'Sync included files outside selected package' }
        if (!(Test-Path -LiteralPath (Join-Path $consumer 'deps/.wosy-pins/lib') -PathType Leaf)) { throw 'Installed provenance receipt absent' }
        if ((Get-FileHash -LiteralPath $lock -Algorithm SHA256).Hash -cne $lockHash) { throw 'Sync changed authored lock bytes' }
        Write-Host 'PASS Git dependency add, exact checkout sync and repeat on hosted Windows'
    }
    'git-https' {
        $origin = 'https://github.com/wosyai/lang.git'
        $package = 'stdlib/wosy.toml'
        $seed = 'a4250c4e4fb087f96d0bf1ef0acc8268c29ae393'
        $consumer = Join-Path $scratch 'https_consumer'
        $fresh = Join-Path $scratch 'https_recovered'
        [void][IO.Directory]::CreateDirectory($consumer)
        [void][IO.Directory]::CreateDirectory($fresh)
        Set-Location $consumer
        Run-Native $wosy @('init')
        $lock = Join-Path $consumer 'wosy.lock'
        $lockText = [IO.File]::ReadAllText($lock)
        if (!$lockText.Contains($origin) -or !$lockText.Contains('stdlib')) { throw 'Expected HTTPS origin and monorepo package path' }
        $match = [regex]::Match($lockText, 'rev\s*=\s*"([0-9a-f]{40})"')
        if (!$match.Success -or $match.Groups[1].Value -cne $seed) { throw 'Exact seeded std revision not locked' }
        $pin = $match.Groups[1].Value
        $selected = Join-Path $consumer 'deps/std/wosy.toml'
        $lockHash = (Get-FileHash -LiteralPath $lock -Algorithm SHA256).Hash
        # Verify the manifest independently against the public, immutable Git object
        # named by the exact lock. This is never used as input to the product.
        $rawManifest = Join-Path $scratch 'https-reference-wosy.toml'
        $rawUrl = "https://raw.githubusercontent.com/wosyai/lang/$pin/$package"
        Run-Native 'curl.exe' @('--disable','--fail','--silent','--show-error','--proto','=https','--max-time','45','--output',$rawManifest,$rawUrl)
        $sourceHash = (Get-FileHash -LiteralPath $rawManifest -Algorithm SHA256).Hash
        Run-Native $wosy @('dep','sync')
        if ((Get-FileHash -LiteralPath $selected -Algorithm SHA256).Hash -cne $sourceHash) { throw 'HTTPS sync did not install the pinned Git manifest' }
        if ((Get-FileHash -LiteralPath $lock -Algorithm SHA256).Hash -cne $lockHash) { throw 'HTTPS sync changed authored lock bytes' }
        foreach ($name in 'wosy.toml','wosy.lock') {
            Copy-Item -LiteralPath (Join-Path $consumer $name) -Destination (Join-Path $fresh $name)
        }
        if (Test-Path -LiteralPath (Join-Path $fresh 'deps')) { throw 'Clean consumer unexpectedly has an installed generation' }
        Set-Location $fresh
        Run-Native $wosy @('dep','sync')
        Run-Native $wosy @('dep','sync')
        if ((Get-FileHash -LiteralPath (Join-Path $fresh 'deps/std/wosy.toml') -Algorithm SHA256).Hash -cne $sourceHash) { throw 'Locked HTTPS restore produced different package bytes' }
        if ((Get-FileHash -LiteralPath (Join-Path $fresh 'wosy.lock') -Algorithm SHA256).Hash -cne $lockHash) { throw 'HTTPS sync changed authored lock bytes' }
        if (!(Test-Path -LiteralPath (Join-Path $fresh 'deps/.wosy-pins/std') -PathType Leaf)) { throw 'HTTPS provenance receipt absent' }
        if (Test-Path -LiteralPath (Join-Path $fresh 'deps/std/Cargo.toml')) { throw 'Restore copied the enclosing repository' }
        Write-Host "PASS HTTPS clean exact restore + repeat from stock pin $pin"
        $added = Join-Path $scratch 'https_added'
        [void][IO.Directory]::CreateDirectory($added)
        Set-Location $added
        [IO.File]::WriteAllText((Join-Path $added 'wosy.toml'), "[package]`nname = `"https_added`"`n")
        [IO.File]::WriteAllText((Join-Path $added 'wosy.lock'), "version = 1`n")
        Run-Native $wosy @('dep','add',$origin,'--path',$package)
        if (Test-Path -LiteralPath 'deps/std') { throw 'HTTPS dep add published before sync' }
        Run-Native $wosy @('dep','sync')
        Run-Native $wosy @('dep','update')
        if (!(Test-Path -LiteralPath 'deps/std/wosy.toml' -PathType Leaf)) { throw 'HTTPS add/sync/update lost the selected module' }
        Write-Host 'PASS anonymous HTTPS dep add/sync/update in an authored consumer'
        Set-Location $consumer
        Use-Msvc
        $env:PATH = "$llvmBin;$wasmtimeDir;$env:PATH"
        # Authoring dep snapshot on Windows is not implemented at this pin.
        # Replay the project-owned patch produced by the exact Dev2 on Linux.
        $recipePatch = Join-Path $env:GITHUB_WORKSPACE 'recipe/.github/dev2-oneoff/fixtures/patches'
        Copy-Item -LiteralPath $recipePatch -Destination (Join-Path $consumer 'patches') -Recurse
        Run-Native $wosy @('dep','sync')
        $policy = Join-Path $consumer 'deps/std/src/integer_modes.w'
        $patchedHash = (Get-FileHash -LiteralPath $policy -Algorithm SHA256).Hash
        Run-Native $wosy @('dep','sync')
        if ((Get-FileHash -LiteralPath $policy -Algorithm SHA256).Hash -cne $patchedHash -or (Get-FileHash -LiteralPath $lock -Algorithm SHA256).Hash -cne $lockHash) {
            throw 'Repeated patched sync did not preserve the selected policy and immutable lock'
        }
        if (![IO.File]::ReadAllText($policy).Contains('core.add_wrapping<u8>(core.add_wrapping<u8>(left, right), 1)')) { throw 'Windows did not replay the project-owned policy patch' }
        [IO.File]::WriteAllText((Join-Path $consumer 'src/main.w'), "%%start`nu8 a = 1 +@ 10;`nif (a != 12) { core.system_panic(); };`n%%end`n")
        foreach ($profile in 'dev','wasm') {
            Run-Native $wosy @('build','app','--profile',$profile)
            Run-Native $wosy @('run','app','--profile',$profile)
        }
        Write-Host 'PASS patched integer policy used by Native64 and WASI P1'
        [IO.File]::AppendAllText($env:GITHUB_STEP_SUMMARY, "Windows x64 verified source: $exact; stock Native64/WASI P1 offline, HTTPS restore and policy patch replay passed. Patch authoring (dep snapshot) is not implemented on this host.`n")
    }
}
Write-Host "PASS phase $Phase for $exact"
