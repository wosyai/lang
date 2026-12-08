$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'run-program.ps1')
$Forward = @('run', $env:WOSY_ARTIFACT_EXECUTABLE)
$Forward += (Get-WosyProgramArguments -RunnerArguments $args)
$Wasmtime = (Get-Command wasmtime.exe -CommandType Application -TotalCount 1).Path
exit (Invoke-WosyProgram -Executable $Wasmtime -ProgramArguments $Forward)
