$ErrorActionPreference = 'Stop'
$artifact = (Get-Content -LiteralPath $args[0] -Raw -Encoding UTF8 | ConvertFrom-Json).executable
$forward = @()
for ($i = 2; $i -lt $args.Length; $i++) { $forward += $args[$i] }
& wasmtime run $artifact @forward
exit $LASTEXITCODE