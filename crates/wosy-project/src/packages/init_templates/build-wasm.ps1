param([string] $Partition, [string] $OutputDirectory, [string] $Manifest, [string] $Runtime)
$ErrorActionPreference = 'Stop'
$main = Join-Path $OutputDirectory 'main.o'
$start = Join-Path $OutputDirectory 'start.o'
$runtimeObject = Join-Path $OutputDirectory 'runtime.o'
& clang --target=wasm32-wasi -c -x ir $Partition -o $main
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& clang --target=wasm32-wasi -c -x ir scripts/start.ll -o $start
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& clang --target=wasm32-wasi -c -x ir $Runtime -o $runtimeObject
if ($LASTEXITCODE) { exit $LASTEXITCODE }
& wasm-ld --no-entry --allow-undefined --export=_start $main $start $runtimeObject -o (Join-Path $OutputDirectory 'main')
exit $LASTEXITCODE