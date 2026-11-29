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
function Invoke-Stage([string]$Name,[string]$Application,[string[]]$Arguments,[int]$MaxSeconds,[string]$ProgressPath,[long]$OutputLimit=0) {
    Mark "BEGIN $Name deadline_s=$MaxSeconds"
    $clock=[Diagnostics.Stopwatch]::StartNew()
    $start=[Diagnostics.ProcessStartInfo]::new($Application)
    $start.UseShellExecute=$false
    $start.CreateNoWindow=$true
    $start.WorkingDirectory=$root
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
        if ($process.ExitCode) { throw "$Name returned $($process.ExitCode): $($err.Result.Trim())" }
        Mark "PASS $Name elapsed_s=$([math]::Round($clock.Elapsed.TotalSeconds,2))"
        return $out.Result.Trim()
    } finally {
        if (!$process.HasExited) { $process.Kill($true) }
        $process.Dispose()
    }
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
            if ($name -imatch 'xml2') { throw "LLVM external static dependency missing from pinned archive: $name" }
            $resolved=$sdk | ForEach-Object {Join-Path $_ $name} | Where-Object {Test-Path -LiteralPath $_ -PathType Leaf} | Select-Object -First 1
            if (!$resolved) { throw "LLVM system dependency absent from package/x64 MSVC SDK LIB: $name" }
        }
        Mark "RESOLVED $name -> $resolved"
    }
    $resource=Invoke-Stage ClangResource $clang @('-print-resource-dir') 30
    if (!(Test-Path -LiteralPath (Join-Path $resource 'include') -PathType Container)) { throw 'Clang resource headers missing' }
    [void](Invoke-Stage ClangVersion $clang @('--version') 30)
    Mark 'PASS official LLVM Windows archive provisioning preflight (no Wosy build, no Git transport)'
} finally {
    if ((Split-Path -Parent $root) -cne $parent -or
        (Split-Path -Leaf $root) -cnotmatch '^wosy-llvmqa-[0-9a-f]{10}$' -or
        ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Refusing unexpected cleanup path' }
    Mark 'BEGIN cleanup'
    Remove-Item -LiteralPath $root -Recurse -Force
    Mark 'PASS cleanup'
}
