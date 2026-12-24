#Requires -Version 5.1
# Run the public FATHER Lean probes and save full logs.
# Does not modify source files or publication/VALIDATION.md.
$ErrorActionPreference = 'Continue'

$repoRoot = Split-Path -Parent $PSScriptRoot
$leanDir = Join-Path $repoRoot 'probes\lean-core'
$stamp = (Get-Date).ToUniversalTime().ToString('yyyyMMddTHHmmssZ')
$logDir = Join-Path $repoRoot (Join-Path 'replication\logs' $stamp)
New-Item -ItemType Directory -Force -Path $logDir | Out-Null

function Write-Log {
    param([string]$Text)
    Write-Host $Text
    Add-Content -LiteralPath (Join-Path $logDir 'summary.txt') -Value $Text -Encoding UTF8
}

if (-not (Get-Command lake -ErrorAction SilentlyContinue)) {
    Write-Log 'ERROR: lake was not found on PATH. Install Lean 4.35.0 / elan, reopen the terminal, and retry.'
    exit 2
}

if (-not (Test-Path -LiteralPath (Join-Path $leanDir 'lakefile.lean'))) {
    Write-Log "ERROR: lakefile.lean not found under $leanDir"
    exit 2
}

Write-Log "FATHER replication run $stamp"
Write-Log "Repository root: $repoRoot"
Write-Log "Lean directory: $leanDir"
Set-Location -LiteralPath $leanDir

$commands = @(
    @{ Name = 'lake-version'; Exe = 'lake'; Args = @('--version') },
    @{ Name = 'lake-build'; Exe = 'lake'; Args = @('build') },
    @{ Name = 'father-tests'; Exe = 'lake'; Args = @('exe', 'father_tests') },
    @{ Name = 'father-lambda-tests'; Exe = 'lake'; Args = @('exe', 'father_lambda_tests') },
    @{ Name = 'father-reuse-tests'; Exe = 'lake'; Args = @('exe', 'father_reuse_tests') },
    @{ Name = 'father-reuse'; Exe = 'lake'; Args = @('exe', 'father_reuse') },
    @{ Name = 'father-baseline'; Exe = 'lake'; Args = @('exe', 'father') }
)

$failed = 0
foreach ($c in $commands) {
    $outFile = Join-Path $logDir ($c.Name + '.out.txt')
    $cmdLine = $c.Exe + ' ' + ($c.Args -join ' ')
    Write-Log ("RUN  " + $cmdLine)
    $argList = [string[]]$c.Args
    & $c.Exe @argList *> $outFile
    $code = $LASTEXITCODE
    Add-Content -LiteralPath (Join-Path $logDir 'summary.txt') -Value ("EXIT " + $code + "  " + $cmdLine) -Encoding UTF8
    Write-Host ("EXIT " + $code + "  " + $c.Name)
    if ($code -ne 0) { $failed++ }
}

if ($failed -gt 0) {
    Write-Log ("FAILED commands: " + $failed + ". Logs: " + $logDir)
    exit 1
}

Write-Log ("All commands completed with exit code 0. Logs: " + $logDir)
exit 0
