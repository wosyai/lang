param([string] $Partition, [string] $OutputDirectory, [string] $Manifest, [string] $Runtime)
$ErrorActionPreference = 'Stop'
& clang -x ir $Partition $Runtime -o (Join-Path $OutputDirectory 'main.exe')
exit $LASTEXITCODE