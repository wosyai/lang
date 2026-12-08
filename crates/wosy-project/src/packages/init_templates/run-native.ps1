$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'run-program.ps1')
$Forward = Get-WosyProgramArguments -RunnerArguments $args
exit (Invoke-WosyProgram -Executable $env:WOSY_ARTIFACT_EXECUTABLE -ProgramArguments $Forward)
