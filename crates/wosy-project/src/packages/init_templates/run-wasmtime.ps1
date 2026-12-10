$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'run-program.ps1')
if ($args.Count -eq 1) {
    if ($env:WOSY_EVALUATOR_EXTRA_CAPABILITIES -ne '0') {
        throw 'The stock comptime runner requires a runner configuration that implements the requested build capabilities.'
    }
    if (-not $env:WOSY_EVALUATOR_EXECUTABLE) { throw 'missing evaluator executable' }
    $Wasmtime = (Get-Command wasmtime.exe -CommandType Application -TotalCount 1).Path
    exit (Invoke-WosyProgram -Executable $Wasmtime -ProgramArguments @('run', $env:WOSY_EVALUATOR_EXECUTABLE))
}
$Forward = @('run', $env:WOSY_ARTIFACT_EXECUTABLE)
$Forward += (Get-WosyProgramArguments -RunnerArguments $args)
$Wasmtime = (Get-Command wasmtime.exe -CommandType Application -TotalCount 1).Path
exit (Invoke-WosyProgram -Executable $Wasmtime -ProgramArguments $Forward)
