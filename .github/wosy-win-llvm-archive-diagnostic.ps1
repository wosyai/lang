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
function Invoke-Stage([string]$Name,[string]$Application,[string[]]$Arguments,[int]$MaxSeconds,[switch]$Download) {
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
            if ($Download -and (Test-Path -LiteralPath $asset)) { $bytes=(Get-Item -LiteralPath $asset).Length }
            if ($Download) { Mark "PROGRESS $Name elapsed_s=$([int]$elapsed) bytes=$bytes" }
            else { Mark "PROGRESS $Name elapsed_s=$([int]$elapsed)" }
        }
        if ($process.ExitCode) { throw "$Name returned $($process.ExitCode): $($err.Result.Trim())" }
        Mark "PASS $Name elapsed_s=$([math]::Round($clock.Elapsed.TotalSeconds,2))"
        return $out.Result.Trim()
    } finally {
        if (!$process.HasExited) { $process.Kill($true) }
        $process.Dispose()
    }
}
try {
    $curl=(Get-Command curl.exe -CommandType Application).Source
    $tar=(Get-Command tar.exe -CommandType Application).Source
    $certutil=Join-Path $env:SystemRoot 'System32\certutil.exe'
    $free=[IO.DriveInfo]::new([IO.Path]::GetPathRoot($root)).AvailableFreeSpace
    Mark "TOOLS curl=$curl tar=$tar free_bytes=$free"
    if ($free -lt 8GB) { throw 'Need 8 GiB free for development archive and extracted scratch' }
    $download=Invoke-Stage Download $curl @('--disable','--fail','--silent','--show-error','--location','--max-redirs','4','--proto','=https','--proto-redir','=https','--connect-timeout','30','--max-time','240','--max-filesize','1073741824','--output',$asset,'--write-out','received=%{size_download} curl_time_s=%{time_total} speed_Bps=%{speed_download}',$uri) 240 -Download
    Mark "$download archive_bytes=$((Get-Item -LiteralPath $asset).Length)"
    $hashOutput=Invoke-Stage Checksum $certutil @('-hashfile',$asset,'SHA256') 45
    if (($hashOutput -split '\r?\n' | Where-Object { $_.Trim() -ieq $sha }).Count -ne 1) { throw 'Official LLVM archive hash mismatch' }
    Mark "ARCHIVE integrity=matched sha256=$sha"
    # Windows bsdtar streams xz+tar directly. No intermediate .tar, registry or
    # installer. Replacing it with imperative 7-Zip xz+tar needs an extra disk
    # pass (or a carefully tested raw pipe), so do not speculate on speed here.
    [void](Invoke-Stage Extract $tar @('-xf',$asset,'-C',$root) 240)
    Remove-Item -LiteralPath $asset
    $prefix=Join-Path $root $stem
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
