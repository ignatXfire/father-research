# Regenerate publication/PUBLIC_MANIFEST.json after editing files in this repository.
# Excludes .git, .lake, build outputs, replication logs, and the manifest itself.
$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot
$manifestPath = Join-Path $repoRoot 'publication\PUBLIC_MANIFEST.json'

$files = Get-ChildItem -LiteralPath $repoRoot -Recurse -File -Force | Where-Object {
    $rel = $_.FullName.Substring($repoRoot.Length + 1).Replace('\', '/')
    if ($rel -eq 'publication/PUBLIC_MANIFEST.json') { return $false }
    if ($rel -match '(^|/)\.git(/|$)') { return $false }
    if ($rel -match '(^|/)\.lake(/|$)') { return $false }
    if ($rel -match '(^|/)target(/|$)') { return $false }
    if ($rel -match '^replication/logs(/|$)') { return $false }
    return $true
} | Sort-Object FullName

$entries = @()
$total = 0
foreach ($f in $files) {
    $rel = $f.FullName.Substring($repoRoot.Length + 1).Replace('\', '/')
    $hash = (Get-FileHash -LiteralPath $f.FullName -Algorithm SHA256).Hash.ToLowerInvariant()
    $entries += [ordered]@{ path = $rel; bytes = [int64]$f.Length; sha256 = $hash }
    $total += $f.Length
}

$manifest = [ordered]@{
    name = 'FATHER public research snapshot'
    version = '0.1.0'
    date = '2026-12-24'
    authors = @('Ignat Makharynskyi (@ignatXfire)')
    license = 'Apache-2.0'
    file_count = $entries.Count
    total_bytes = [int64]$total
    note = 'This manifest excludes itself. It records the public snapshot files, not any private databases, chats, or runtime data.'
    files = $entries
}

$json = $manifest | ConvertTo-Json -Depth 6
Set-Content -LiteralPath $manifestPath -Value $json -Encoding UTF8
Write-Host ("Wrote PUBLIC_MANIFEST.json: " + $entries.Count + " files, " + $total + " bytes")
