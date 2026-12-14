#Requires -Version 7.3
param([switch]$FetchCache)
$ErrorActionPreference = 'Stop'
$env:LEAN_NUM_THREADS = '1'
Push-Location $PSScriptRoot
try {
  $version = (Get-Content lean-toolchain -Raw).Trim().Split(':')[-1].TrimStart('v')
  $actual = lean --version
  if ($LASTEXITCODE -or $actual -notmatch [regex]::Escape("version $version,")) {throw "Expected Lean $version, got $actual"}
  Write-Host $actual
  if ($FetchCache) {
    $env:MATHLIB_NO_CACHE_ON_UPDATE = '1'
    $imports = @(Get-ChildItem PolydiscLean -Filter '*.lean' -Recurse -File |
      Select-String '^import (Mathlib(?:\.[\w'']+)+)\s*$' |
      ForEach-Object {$_.Matches[0].Groups[1].Value} | Sort-Object -Unique)
    if (!$imports.Count) {throw 'No Mathlib imports found'}
    Write-Host "Fetching the dependency closure of $($imports.Count) Mathlib imports"
    lake exe cache get @imports
    if ($LASTEXITCODE) {throw 'Cache retrieval failed'}
  }
  Write-Host 'Building PolydiscLean'
  lake build 2>&1 | Tee-Object -FilePath build.log
  if ($LASTEXITCODE) {throw 'Build failed'}
  lake env lean PolydiscLean/MainTheorems.lean > main.log 2>&1
  if ($LASTEXITCODE) {Get-Content main.log -Tail 40; throw 'MainTheorems failed'}
  lake env lean MainAudit.lean > audit.log 2>&1
  if ($LASTEXITCODE) {Get-Content audit.log -Tail 40; throw 'MainAudit failed'}
  & ./Report.ps1
} finally {
  Pop-Location
}
