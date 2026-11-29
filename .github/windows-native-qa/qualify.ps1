# Windows hosted ephemeral Actions only. Deliberately no Wosy builds or Git test.
$ErrorActionPreference='Stop'
function Mark([string]$Message) {
    Write-Host ("{0:O} {1}" -f [DateTime]::UtcNow,$Message)
    [Console]::Out.Flush()
}
if ($env:GITHUB_ACTIONS -cne 'true' -or $env:RUNNER_OS -cne 'Windows' -or $env:RUNNER_ENVIRONMENT -cne 'github-hosted' -or $env:RUNNER_ARCH -cne 'X64' -or [Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') {
    throw 'Requires one ephemeral GitHub-hosted Windows x64 runner'
}
$stem='clang+llvm-18.1.8-x86_64-pc-windows-msvc'
$uri='https://github.com/llvm/llvm-project/releases/download/llvmorg-18.1.8/clang%2Bllvm-18.1.8-x86_64-pc-windows-msvc.tar.xz'
$sha='22c5907db053026cc2a8ff96d21c0f642a90d24d66c23c6d28ee7b1d572b82e8'
$parent=(Resolve-Path -LiteralPath $env:RUNNER_TEMP).ProviderPath
$root=Join-Path $parent ('wosy-llvmqa-'+[Guid]::NewGuid().ToString('N').Substring(0,10))
Mark "BEGIN LLVM 18.1.8 archive-only qualification; run=$env:GITHUB_RUN_ID image=$env:ImageVersion"
if (Test-Path -LiteralPath $root) { throw 'Scratch collision' }
[void][IO.Directory]::CreateDirectory($root)
$asset=Join-Path $root "$stem.tar.xz"
function Invoke-Stage([string]$Name,[string]$Application,[string[]]$Arguments,[int]$MaxSeconds,[string]$ProgressPath,[long]$OutputLimit=0,[string]$WorkingDirectory=$root) {
    Mark "BEGIN $Name deadline_s=$MaxSeconds"
    $clock=[Diagnostics.Stopwatch]::StartNew()
    $start=[Diagnostics.ProcessStartInfo]::new($Application)
    $start.UseShellExecute=$false
    $start.CreateNoWindow=$true
    $start.WorkingDirectory=$WorkingDirectory
    $start.RedirectStandardOutput=$true
    $start.RedirectStandardError=$true
    foreach($arg in $Arguments) { $start.ArgumentList.Add($arg) }
    $process=[Diagnostics.Process]::Start($start)
    try {
        $out=$process.StandardOutput.ReadToEndAsync()
        $err=$process.StandardError.ReadToEndAsync()
        while (!$process.WaitForExit(15000)) {
            $elapsed=$clock.Elapsed.TotalSeconds
            if ($elapsed -ge $MaxSeconds) {
                $process.Kill($true)
                [void]$process.WaitForExit(5000)
                throw "TIMEOUT $Name elapsed_s=$([int]$elapsed)"
            }
            $bytes=0L
            if ($ProgressPath -and (Test-Path -LiteralPath $ProgressPath)) {
                if (Test-Path -LiteralPath $ProgressPath -PathType Container) {
                    $bytes=(Get-ChildItem -LiteralPath $ProgressPath -Recurse -File -ErrorAction SilentlyContinue | Measure-Object Length -Sum).Sum
                } else { $bytes=(Get-Item -LiteralPath $ProgressPath).Length }
            }
            if ($OutputLimit -and $bytes -gt $OutputLimit) { throw "Output byte limit exceeded: $Name bytes=$bytes" }
            if ($ProgressPath) { Mark "PROGRESS $Name elapsed_s=$([int]$elapsed) bytes=$bytes" }
            else { Mark "PROGRESS $Name elapsed_s=$([int]$elapsed)" }
        }
        if ($OutputLimit -and (Test-Path -LiteralPath $ProgressPath) -and (Get-Item -LiteralPath $ProgressPath).Length -gt $OutputLimit) { throw "Output byte limit exceeded: $Name" }
        if ($process.ExitCode) {
            if ($Name -eq 'WindowsInitHandleCanary') { Mark $out.Result.Trim() }
            throw "$Name returned $($process.ExitCode): $($err.Result.Trim())"
        }
        Mark "PASS $Name elapsed_s=$([math]::Round($clock.Elapsed.TotalSeconds,2))"
        return $out.Result.Trim()
    } finally {
        if (!$process.HasExited) { $process.Kill($true) }
        $process.Dispose()
    }
}
function Restore-ExactLibXml([string]$LlvmLib) {
    $cmake=(Get-Command cmake.exe -CommandType Application | Select-Object -First 1).Source
    $ninja=(Get-Command ninja.exe -CommandType Application | Select-Object -First 1).Source
    $cl=(Get-Command cl.exe -CommandType Application | Select-Object -First 1).Source
    if ($env:VSCMD_ARG_TGT_ARCH -cnotin @('amd64','x64') -or !$env:LIB) { throw 'Initialize x64 MSVC+SDK environment first' }
    Mark "LIBXML tools cmake=$cmake ninja=$ninja cl=$cl"
    $xml=Join-Path $root 'libxml2-2.9.12.tar.xz'
    $xmlUrl='https://download.gnome.org/sources/libxml2/2.9/libxml2-2.9.12.tar.xz'
    $xmlSha='28a92f6ab1f311acf5e478564c49088ef0ac77090d9c719bbc5d518f1fe62eb9'
    [void](Invoke-Stage DownloadLibXml $curl @('--disable','--fail','--silent','--show-error','--location','--max-redirs','3','--proto','=https','--proto-redir','=https','--connect-timeout','20','--max-time','60','--max-filesize','8388608','--output',$xml,$xmlUrl) 60 -ProgressPath $xml -OutputLimit 8MB)
    if ((Get-FileHash -LiteralPath $xml -Algorithm SHA256).Hash -ine $xmlSha) { throw 'GNOME libxml2 source changed' }
    Mark "LIBXML SOURCE sha256=$xmlSha compressed_bytes=$((Get-Item -LiteralPath $xml).Length)"
    $xmlTar=Join-Path $root 'libxml2-2.9.12.tar'
    [void](Invoke-Stage ExpandLibXmlXZ $seven @('x','-y','-bb0',"-o$root",'--',$xml) 45 -ProgressPath $xmlTar -OutputLimit 128MB)
    $xmlTarItem=Get-Item -LiteralPath $xmlTar
    if ($xmlTarItem.PSIsContainer -or $xmlTarItem.Length -eq 0 -or ($xmlTarItem.Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Unexpected GNOME tar member' }
    $src=Join-Path $root 'libxml2-2.9.12'
    [void](Invoke-Stage ExpandLibXmlTar $seven @('x','-y','-bb0',"-o$root",'--',$xmlTar,'libxml2-2.9.12/*') 45 -ProgressPath $src)
    Remove-Item -LiteralPath $xmlTar -Force
    $build=Join-Path $root 'xml-build'
    $stage=Join-Path $root 'xml-prefix'
    if (!(Test-Path -LiteralPath (Join-Path $src 'CMakeLists.txt') -PathType Leaf)) { throw 'Unexpected GNOME libxml2 source layout' }
    # Automake omits this MSVC input. Restore the exact Git-tag template
    # (GNOME libxml2 b48e77cf4f6fa0792c5f4b639707a2b0675e461b, upstream Copyright in the tar).
    $checkedTemplate=Join-Path $PSScriptRoot 'xmlwin32version.h.in'
    $targetTemplate=Join-Path $src 'include/libxml/xmlwin32version.h.in'
    $templateHash='82bf46b7e4883aa5736ce868432b75add5475443bdf5278cfbf0c69aa3b9feb7'
    if ((Get-Item -LiteralPath $checkedTemplate).Length -ne 6170 -or (Get-FileHash -LiteralPath $checkedTemplate -Algorithm SHA256).Hash -ine $templateHash) { throw 'Wrong pinned GNOME MSVC template' }
    if (!(Test-Path -LiteralPath $targetTemplate)) { [IO.File]::Copy($checkedTemplate,$targetTemplate,$false) }
    $templateItem=Get-Item -LiteralPath $targetTemplate
    if ($templateItem.PSIsContainer -or ($templateItem.Attributes -band [IO.FileAttributes]::ReparsePoint) -or $templateItem.Length -ne 6170 -or (Get-FileHash -LiteralPath $targetTemplate -Algorithm SHA256).Hash -ine $templateHash) { throw 'Unverified extracted GNOME MSVC template' }
    Mark 'PASS exact GNOME Windows CMake template'
    # Exact option set from the Windows LLVM 18.1.8 release producer (52ada07).
    $off='C14N CATALOG DEBUG DOCB FTP HTML HTTP ICONV ICU ISO8859X LEGACY LZMA MEM_DEBUG MODULES PATTERN PROGRAMS PUSH PYTHON READER REGEXPS RUN_DEBUG SAX1 SCHEMAS SCHEMATRON TESTS THREAD_ALLOC VALID WRITER XINCLUDE XPATH XPTR ZLIB' -split ' '
    $on='OUTPUT THREADS TREE' -split ' '
    $flags=@($off | ForEach-Object {"-DLIBXML2_WITH_${_}=OFF"}) + @($on | ForEach-Object {"-DLIBXML2_WITH_${_}=ON"})
    $args=@('-S',$src,'-B',$build,'-G','Ninja','-DCMAKE_BUILD_TYPE=Release',"-DCMAKE_INSTALL_PREFIX=$stage","-DCMAKE_MAKE_PROGRAM=$ninja","-DCMAKE_C_COMPILER=$cl",'-DBUILD_SHARED_LIBS=OFF','-DCMAKE_POLICY_VERSION_MINIMUM=3.5')+$flags
    $configure=Invoke-Stage ConfigureLibXml $cmake $args 80
    Mark $configure
    $compile=Invoke-Stage BuildLibXml $cmake @('--build',$build,'--target','install','--parallel','2') 150
    Mark ($compile -split '\r?\n' | Select-Object -Last 1)
    $built=Join-Path $stage 'lib/libxml2s.lib'
    $dest=Join-Path $LlvmLib 'libxml2s.lib'
    if (!(Test-Path -LiteralPath $built -PathType Leaf) -or (Test-Path -LiteralPath $dest)) { throw 'Expected missing LLVM static library was not reproduced exactly' }
    $builtHash=(Get-FileHash -LiteralPath $built -Algorithm SHA256).Hash
    # Private scratch only. Neither redistributable packaging nor system install.
    [IO.File]::Copy($built,$dest,$false)
    if ((Get-FileHash -LiteralPath $dest -Algorithm SHA256).Hash -ne $builtHash) { throw 'Static library copy mismatch' }
    Mark "PASS reproduced libxml2s.lib sha256=$builtHash bytes=$((Get-Item -LiteralPath $dest).Length)"
}
try {
    $curl=(Join-Path $env:SystemRoot 'System32\curl.exe')
    $tool=Get-Command 7z.exe -CommandType Application -ErrorAction SilentlyContinue | Select-Object -First 1
    $seven=if ($tool) { $tool.Source } else { Join-Path $env:ProgramFiles '7-Zip\7z.exe' }
    if (!(Test-Path -LiteralPath $seven -PathType Leaf)) { throw 'Preinstalled 7-Zip was not found; no installation' }
    $sevenInfo=Invoke-Stage SevenZipVersion $seven @('i') 15
    Mark "7-Zip=$($sevenInfo -split '\r?\n' | Select-Object -First 1)"
    $certutil=Join-Path $env:SystemRoot 'System32\certutil.exe'
    $free=[IO.DriveInfo]::new([IO.Path]::GetPathRoot($root)).AvailableFreeSpace
    Mark "TOOLS curl=$curl 7zip=$seven free_bytes=$free"
    if ($free -lt 12GB) { throw 'Need 12 GiB free for development archive and extracted scratch' }
    $download=Invoke-Stage Download $curl @('--disable','--fail','--silent','--show-error','--location','--max-redirs','4','--proto','=https','--proto-redir','=https','--connect-timeout','30','--max-time','240','--max-filesize','1073741824','--output',$asset,'--write-out','received=%{size_download} curl_time_s=%{time_total} speed_Bps=%{speed_download}',$uri) 240 -ProgressPath $asset -OutputLimit 1GB
    Mark "$download archive_bytes=$((Get-Item -LiteralPath $asset).Length)"
    if ((Get-Item -LiteralPath $asset).Length -ne 981666720) { throw "Unexpected official asset byte count" }
    $hashOutput=Invoke-Stage Checksum $certutil @('-hashfile',$asset,'SHA256') 45
    if (($hashOutput -split '\r?\n' | Where-Object { $_.Trim() -ieq $sha }).Count -ne 1) { throw 'Official LLVM archive hash mismatch' }
    Mark "ARCHIVE integrity=matched sha256=$sha"
    $tarFile=Join-Path $root "$stem.tar"
    [void](Invoke-Stage ExpandXZ $seven @('x','-y','-bb0',"-o$root",'--',$asset) 150 -ProgressPath $tarFile -OutputLimit 8GB)
    $siblings=@(Get-ChildItem -LiteralPath $root -Force)
    if ($siblings.Count -ne 2 -or !(Test-Path -LiteralPath $tarFile -PathType Leaf) -or
        ((Get-Item -LiteralPath $tarFile).Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Unexpected XZ output layout' }
    Mark "XZ expanded_bytes=$((Get-Item -LiteralPath $tarFile).Length)"
    Remove-Item -LiteralPath $asset
    $selection=@("$stem/bin/llvm-config.exe","$stem/bin/clang.exe","$stem/bin/*.dll","$stem/include/*","$stem/lib/*")
    $prefix=Join-Path $root $stem
    [void](Invoke-Stage SelectTar $seven (@('x','-y','-bb0',"-o$root",'--',$tarFile)+$selection) 90 -ProgressPath $prefix)
    Remove-Item -LiteralPath $tarFile
    if (!(Test-Path -LiteralPath $prefix -PathType Container)) { throw 'Expected selected top-level directory missing' }
    $outputs=@(Get-ChildItem -LiteralPath $prefix -Recurse -File)
    Mark "TAR selected_files=$($outputs.Count) selected_bytes=$(($outputs | Measure-Object Length -Sum).Sum)"
    $llvm=Join-Path $prefix 'bin\llvm-config.exe'
    $clang=Join-Path $prefix 'bin\clang.exe'
    if (!(Test-Path -LiteralPath $llvm -PathType Leaf) -or !(Test-Path -LiteralPath $clang -PathType Leaf)) { throw 'Archive missing native LLVM developer executables' }
    $ver=Invoke-Stage LLVMVersion $llvm @('--version') 30
    if ($ver -cne '18.1.8') { throw "Wrong LLVM runtime version: $ver" }
    $reportedPrefix=Invoke-Stage LLVMInstalledPrefix $llvm @('--prefix') 30
    $libdir=Invoke-Stage LLVMLibdir $llvm @('--libdir') 30
    $includedir=Invoke-Stage LLVMIncludedir $llvm @('--includedir') 30
    if ([IO.Path]::GetFullPath($reportedPrefix) -ine [IO.Path]::GetFullPath($prefix) -or
        [IO.Path]::GetFullPath($libdir) -ine (Join-Path $prefix 'lib') -or
        [IO.Path]::GetFullPath($includedir) -ine (Join-Path $prefix 'include') -or
        !(Test-Path -LiteralPath (Join-Path $includedir 'llvm-c\Core.h') -PathType Leaf)) {
        throw 'LLVM prefix/library/header do not match the owned development tree'
    }
    $libnames=Invoke-Stage LLVMStaticLibnames $llvm @('--link-static','--libnames') 30
    $names=@($libnames -split '\s+' | Where-Object { $_ })
    if ($names.Count -eq 0) { throw 'No static library list' }
    $staticBytes=0L
    foreach($name in $names) {
        if ([IO.Path]::GetFileName($name) -cne $name -or
            !(Test-Path -LiteralPath (Join-Path $libdir $name) -PathType Leaf)) { throw "Missing static LLVM library $name" }
        $staticBytes+=(Get-Item -LiteralPath (Join-Path $libdir $name)).Length
    }
    $system=Invoke-Stage LLVMSystemLibs $llvm @('--link-static','--system-libs') 30
    Mark "LLVM VERSION=$ver static_libraries=$($names.Count) extracted_static_bytes=$staticBytes system_libs=$system"
    foreach($match in [regex]::Matches($system,'"(?:[A-Za-z]:[\\/]|\\\\)[^"]+"|(?:[A-Za-z]:[\\/]|\\\\)[^\s"]+')) {
        $lib=$match.Value.Trim('"')
        if (!(Test-Path -LiteralPath $lib -PathType Leaf)) { throw "LLVM references unavailable absolute dependency: $lib" }
    }
    # llvm-config prints bare names too; never satisfy a release LibXml2
    # requirement using an unrelated runner dependency. SDK libs use x64 LIB.
    $sdk=@($env:LIB -split ';' | Where-Object { $_ -and (Test-Path -LiteralPath $_ -PathType Container) })
    $bare=@([regex]::Matches($system,'(?<!\S)[A-Za-z0-9_.-]+\.lib(?!\S)') | ForEach-Object Value)
    foreach($name in $bare) {
        $resolved=Join-Path $libdir $name
        if (!(Test-Path -LiteralPath $resolved -PathType Leaf)) {
            if ($name -ieq 'libxml2s.lib') { Restore-ExactLibXml $libdir }
            elseif ($name -imatch 'xml2') { throw "Unexpected LLVM external dependency: $name" }
            if (!(Test-Path -LiteralPath $resolved -PathType Leaf)) { $resolved=$sdk | ForEach-Object {Join-Path $_ $name} | Where-Object {Test-Path -LiteralPath $_ -PathType Leaf} | Select-Object -First 1 }
            if (!$resolved) { throw "LLVM system dependency absent from package/x64 MSVC SDK LIB: $name" }
        }
        Mark "RESOLVED $name -> $resolved"
    }
    $resource=Invoke-Stage ClangResource $clang @('-print-resource-dir') 30
    if (!(Test-Path -LiteralPath (Join-Path $resource 'include') -PathType Container)) { throw 'Clang resource headers missing' }
    [void](Invoke-Stage ClangVersion $clang @('--version') 30)
    Mark 'PASS official LLVM Windows archive and exact ephemeral static dependency preflight'
    if (!$env:WOSY_WINDOWS_QUALIFICATION_SOURCE -or !$env:WOSY_WINDOWS_QUALIFICATION_RECIPE) { throw 'Exact Wosy source and live recipe paths required' }
    $source=(Resolve-Path -LiteralPath $env:WOSY_WINDOWS_QUALIFICATION_SOURCE).ProviderPath
    $recipe=(Resolve-Path -LiteralPath $env:WOSY_WINDOWS_QUALIFICATION_RECIPE).ProviderPath
    $fixtureHash='71e6cab1db30d214333198839537aea2e39a3628536dd102f235ae2cafcac406'
    if ((Get-FileHash -LiteralPath $recipe -Algorithm SHA256).Hash -ine $fixtureHash) { throw 'Wrong or altered exact native fixture' }
    $git=(Get-Command git.exe -CommandType Application | Select-Object -First 1).Source
    $cargo=(Get-Command cargo.exe -CommandType Application | Select-Object -First 1).Source
    $ps51=Join-Path $env:SystemRoot 'System32/WindowsPowerShell/v1.0/powershell.exe'
    $base=Invoke-Stage VerifyBase $git @('rev-parse','HEAD') 15 -WorkingDirectory $source
    $tree=Invoke-Stage VerifyTree $git @('write-tree') 15 -WorkingDirectory $source
    if ($base -cne '7dc91bd4cd637c8a3798239d9e2481ccf47d56a4' -or $tree -cne '7504237aae14f5fac23113aabd3e3c3ab004b51d') {
        throw 'Wrong frozen Wosy base or index'
    }
    [void](Invoke-Stage VerifyWorkingFiles $git @('diff','--exit-code') 15 -WorkingDirectory $source)
    if (Invoke-Stage VerifyNoUnknownFiles $git @('ls-files','--others','--exclude-standard') 15 -WorkingDirectory $source) { throw 'Unexpected untracked source files' }
    $previous=@{}
    foreach($key in @('PATH','LLVM_SYS_181_PREFIX','CARGO_TARGET_DIR','CARGO_NET_OFFLINE','GIT_ALLOW_PROTOCOL','PSModulePath')) {
        $previous[$key]=[Environment]::GetEnvironmentVariable($key,'Process')
    }
    try {
        $env:PATH="$(Join-Path $prefix 'bin');$env:PATH"
        $env:LLVM_SYS_181_PREFIX=$prefix
        $env:CARGO_TARGET_DIR=Join-Path $root 'wosy-target'
        $env:CARGO_NET_OFFLINE='true'
        $env:GIT_ALLOW_PROTOCOL='file'
        # A child Windows PowerShell must find its native built-in modules,
        # not the inherited PowerShell 7 module search path.
        $ps51Modules=Join-Path (Split-Path -Parent $ps51) 'Modules'
        if (!(Test-Path -LiteralPath $ps51Modules -PathType Container)) { throw 'Windows PowerShell system modules are missing' }
        $env:PSModulePath=$ps51Modules
        [void](Invoke-Stage VerifyNativePowerShellUtility $ps51 @('-NoProfile','-NonInteractive','-Command','Import-Module Microsoft.PowerShell.Utility -ErrorAction Stop; Get-Command Get-FileHash, Start-Process -ErrorAction Stop | Out-Null') 30)
        [Environment]::SetEnvironmentVariable('PSModulePath',$previous['PSModulePath'],'Process')
        $initTests=Invoke-Stage WindowsInitHandleCanary $cargo @('test','--release','--offline','--locked','-p','wosy-project','--lib','--jobs','2','packages::init::windows::tests::','--','--nocapture','--test-threads=1') 480 -WorkingDirectory $source
        Mark $initTests
        if (!$initTests.Contains('4 passed; 0 failed') -or !$initTests.Contains('legacy destination')) { throw 'Native init tests did not report all four exact cases' }
        $buildArgs=@('build','--release','--offline','--locked','-p','wosy-cli','--jobs','2')
        $builtCli=Join-Path $env:CARGO_TARGET_DIR 'release/wosy.exe'
        $defaultCli=Join-Path $root 'wosy-default.exe'
        $privateCli=Join-Path $root 'wosy-private.exe'
        [void](Invoke-Stage BuildDefaultWosy $cargo $buildArgs 960 -WorkingDirectory $source)
        [IO.File]::Copy($builtCli,$defaultCli,$false)
        [void](Invoke-Stage BuildPrivateWosy $cargo ($buildArgs+@('--features','private-windows-reviewed-https')) 360 -WorkingDirectory $source)
        [IO.File]::Copy($builtCli,$privateCli,$false)
        $defaultSha=(Get-FileHash -LiteralPath $defaultCli -Algorithm SHA256).Hash
        $privateSha=(Get-FileHash -LiteralPath $privateCli -Algorithm SHA256).Hash
        if ($defaultSha -eq $privateSha) { throw 'Private/default executables unexpectedly identical' }
        Mark "PASS linked Wosy exact tree=$tree default_sha=$defaultSha private_sha=$privateSha"
        [Environment]::SetEnvironmentVariable('GIT_ALLOW_PROTOCOL',$previous['GIT_ALLOW_PROTOCOL'],'Process')
        $env:PSModulePath=$ps51Modules
        $qa=Invoke-Stage ExactPinnedGitFixture $ps51 @('-NoProfile','-File',$recipe,'-QualifiedExe',$privateCli,'-DefaultExe',$defaultCli,'-QualifiedSha',$privateSha,'-DefaultSha',$defaultSha,'-GitExe',$git) 180
        Mark $qa
        if (!$qa.Contains('Windows private reviewed HTTPS exact add/sync/build/run and offline no-op PASS')) { throw 'Qualification receipt missing' }
    } finally {
        foreach($key in $previous.Keys) { [Environment]::SetEnvironmentVariable($key,$previous[$key],'Process') }
    }
} finally {
    if ((Split-Path -Parent $root) -cne $parent -or
        (Split-Path -Leaf $root) -cnotmatch '^wosy-llvmqa-[0-9a-f]{10}$' -or
        ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Refusing unexpected cleanup path' }
    Mark 'BEGIN cleanup'
    Remove-Item -LiteralPath $root -Recurse -Force
    Mark 'PASS cleanup'
}
