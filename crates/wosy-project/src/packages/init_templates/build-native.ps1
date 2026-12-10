param($Partition, $OutputDirectory, $Manifest, $Runtime)
$ErrorActionPreference = 'Stop'
$Artifact = Get-Content -LiteralPath $Manifest -Raw -Encoding UTF8 | ConvertFrom-Json
if (-not $Runtime) {
    if (-not $Artifact.module) { throw 'missing evaluator executable' }
    & clang.exe -x ir $Partition -o $Artifact.module
    exit $LASTEXITCODE
}
& clang.exe -x ir $Partition $Runtime -o $Artifact.executable
exit $LASTEXITCODE
