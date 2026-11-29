#Requires -Version 5.1
[CmdletBinding()]
param(
 [Parameter(Mandatory)][string]$QualifiedExe,
 [Parameter(Mandatory)][string]$DefaultExe,
 [Parameter(Mandatory)][ValidatePattern('^[0-9a-fA-F]{64}$')][string]$QualifiedSha,
 [Parameter(Mandatory)][ValidatePattern('^[0-9a-fA-F]{64}$')][string]$DefaultSha,
 [Parameter(Mandatory)][string]$GitExe
)
# Separate explicitly approved live step, only the exact fixed reviewed commit.
# Use Windows x64, -NoProfile, verified exact source tree and existing tools.
$ErrorActionPreference='Stop'
if ($PSVersionTable.PSEdition -ne 'Desktop' -or
    [Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') { throw 'Wrong native host' }
$QualifiedExe=(Resolve-Path -LiteralPath $QualifiedExe).ProviderPath
$DefaultExe=(Resolve-Path -LiteralPath $DefaultExe).ProviderPath
$GitExe=(Resolve-Path -LiteralPath $GitExe).ProviderPath
if ((Get-FileHash -LiteralPath $QualifiedExe).Hash -ne $QualifiedSha -or
    (Get-FileHash -LiteralPath $DefaultExe).Hash -ne $DefaultSha -or $QualifiedSha -eq $DefaultSha) {
    throw 'Unexpected tested binary identity'
}
$root=Join-Path ([IO.Path]::GetTempPath()) ('wosy_httpsqa_'+[guid]::NewGuid().ToString('N').Substring(0,10))
if (Test-Path -LiteralPath $root) { throw 'Existing QA root' }
[void][IO.Directory]::CreateDirectory($root)
$oldPath=$env:PATH
$oldPolicy=$env:GIT_ALLOW_PROTOCOL
$origin='https://github.com/wosyai/lang.git'
$commit='4fb804b663eb11ce73591bc39113979f10db13d0'
function Run-Wosy {
    & $QualifiedExe @args
    if ($LASTEXITCODE) { throw "Qualified Wosy failed: $($args -join ' ')" }
}
function File-Hash($relative) { (Get-FileHash -LiteralPath $relative).Hash }
try {
    $env:PATH="$(Split-Path -Parent $GitExe);$oldPath"
    Push-Location -LiteralPath $root
    try {
        Run-Wosy init
        $initial=File-Hash 'wosy.toml'
        $initialLock=File-Hash 'wosy.lock'
        # These checks must never use the network.
        $env:GIT_ALLOW_PROTOCOL='file'
        $negative = Start-Process -FilePath $DefaultExe -ArgumentList @('dep','add',$origin,'--path','stdlib') `
          -WorkingDirectory $root -WindowStyle Hidden -Wait -PassThru `
          -RedirectStandardError "$root\default.log" -RedirectStandardOutput "$root\default.stdout"
        if (!$negative.ExitCode -or !((Get-Content -LiteralPath "$root\default.log" -Raw).Contains('owned project-relative'))) {
            throw 'Default CLI unexpectedly admitted HTTPS'
        }
        $negative = Start-Process -FilePath $QualifiedExe -ArgumentList @('dep','add',$origin,'--path','stdlib') `
          -WorkingDirectory $root -WindowStyle Hidden -Wait -PassThru `
          -RedirectStandardError "$root\policy.log" -RedirectStandardOutput "$root\policy.stdout"
        if (!$negative.ExitCode -or !((Get-Content -LiteralPath "$root\policy.log" -Raw).Contains('excluded by GIT_ALLOW_PROTOCOL'))) {
            throw 'Private CLI did not respect file-only policy'
        }
        if ((File-Hash 'wosy.toml') -ne $initial -or ((File-Hash 'wosy.lock') -ne $initialLock) -or (Test-Path -LiteralPath 'deps')) {
            throw 'Negative checks left unexpected outputs'
        }
        # Caller must already have authorized the one exact live destination.
        if ($oldPolicy -and ($oldPolicy.Split(':') -cnotcontains 'https')) { throw 'Host policy denies HTTPS' }
        $env:GIT_ALLOW_PROTOCOL=$oldPolicy
        Run-Wosy dep add $origin --path stdlib
        $lock=Get-Content -LiteralPath 'wosy.lock' -Raw
        if (!$lock.Contains($origin) -or !$lock.Contains($commit) -or (Test-Path -LiteralPath 'deps')) {
            throw 'Wrong add/lock state'
        }
        Run-Wosy dep sync
        $expected=@{
            'deps/std/wosy.toml'='641d07df9234f0e0e94098241bf01c6fb6a8d2af'
            'deps/std/src/bootstrap.w'='03de71f515769fabcde385347cbf89a40587dafb'
            'deps/std/src/wasi/preview1.w'='8229b948443b067d6ff89cae90d0836fff7fde17'
        }
        foreach ($path in $expected.Keys) {
            $result=& $GitExe hash-object --no-filters -- $path
            if ($LASTEXITCODE -or $result -cne $expected[$path]) { throw "Reviewed blob mismatch: $path" }
        }
        Run-Wosy build
        Run-Wosy run
        $lockHash=File-Hash 'wosy.lock'
        $env:GIT_ALLOW_PROTOCOL='file'
        Run-Wosy dep sync
        if ((File-Hash 'wosy.lock') -ne $lockHash) { throw 'No-op changed exact lock' }
        'Windows private reviewed HTTPS exact add/sync/build/run and offline no-op PASS'
    } finally { Pop-Location }
} finally {
    $env:PATH=$oldPath
    $env:GIT_ALLOW_PROTOCOL=$oldPolicy
    if ((Split-Path -Parent $root).TrimEnd('\') -cne ([IO.Path]::GetTempPath()).TrimEnd('\') -or
        (Split-Path -Leaf $root) -cnotmatch '^wosy_httpsqa_[0-9a-f]{10}$' -or
        ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint)) { throw 'Unexpected cleanup path' }
    Remove-Item -LiteralPath $root -Force -Recurse
}
