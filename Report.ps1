$ErrorActionPreference="Stop"
foreach($file in 'build.log','main.log','audit.log'){
  if (!(Test-Path $file) -or (Select-String -Path $file -Pattern 'sorryAx|error:' -Quiet)){throw "Check $file"}
}
$log=Get-Content audit.log -Raw
if($log -match 'sorryAx|error:'){throw 'Audit failed'}
$lines=[regex]::Matches($log,"'PolydiscLean\.([\w.']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
$decls=@(Get-Content MainAudit.lean | Where-Object {$_ -match '^#print axioms'})
$n=$decls.Count
if($n -lt 1554){throw "Audit list truncated: $n"}
if($lines.Count -ne $n){throw "Incomplete audit $($lines.Count)/$n"}
$files=Get-ChildItem PolydiscLean,Audit,PolydiscLean.lean,MainAudit.lean -Recurse -File -Filter *.lean
if($files | Select-String '\b(sorry|admit|unsafe|constant|sorryAx)\b'){throw "Scan failed"}
$ax=@($files|Select-String '\baxiom\b')
$expected = @('pauB','deleavalKriegler')
$names = @($ax | ForEach-Object {
  if ($_.Filename -ne 'External.lean' -or $_.Line -notmatch '^axiom (\w+) ') {
    throw 'Unexpected axiom location or declaration'
  }
  $Matches[1]
})
if ($names.Count -ne $expected.Count -or (Compare-Object $expected $names)) {
  throw 'Unexpected axiom'
}
$report=@('# Declaration audit','','See [FINAL_MAP.md](FINAL_MAP.md) and [PROOF_GAPS.md](PROOF_GAPS.md) for scope. The two external results are stated in [External.lean](PolydiscLean/External.lean).','', '|Source and declaration|Dependencies|','|---|---|')
$locations=[Collections.Generic.Dictionary[string,object]]::new([StringComparer]::Ordinal)
foreach($src in $files){
  $scope=@()
  $number=0
  foreach($line in [IO.File]::ReadLines($src.FullName)){
    $number++
    if($line -cmatch '^namespace (\w+)'){$scope+=$Matches[1]}
    if($line -cmatch '^end (\w+)' -and $scope.Count -and $scope[-1] -ceq $Matches[1]){
      $scope=@($scope|Select-Object -SkipLast 1)
    }
    if($line -cmatch '^(?:@\[[^\]]+\] )?(?:theorem|lemma|axiom) (\S+)'){
      $key=($scope+@($Matches[1])) -join '.'
      $locations[$key]=[pscustomobject]@{Path=$src.FullName;LineNumber=$number}
    }
  }
}
if((Get-FileHash MainAudit.lean).Hash -ne (Get-FileHash Audit/AxiomCheck.lean).Hash){throw 'Audit entry mismatch'}
$seen=[Collections.Generic.HashSet[string]]::new([StringComparer]::Ordinal)
foreach($entry in $lines){
  $name=$entry.Groups[1].Value
  if(!$seen.Add("PolydiscLean.$name")){throw "Duplicate $name"}
  $deps=$entry.Groups[2].Value.Trim() -replace '\s+',' '
  if($entry.Groups[2].Success){
    foreach($dep in ($deps -split ',')){
      if($dep.Trim() -cnotin @('propext','Classical.choice','Quot.sound','PolydiscLean.pauB','PolydiscLean.deleavalKriegler')){throw "Unexpected dependency $dep"}
    }
  }else{$deps='None'}
  $hit=$locations["PolydiscLean.$name"]
  if(!$hit){throw $name}
  $file=$hit.Path.Substring((Get-Location).Path.Length+1).Replace('\','/')
  $report+="|[$file L$($hit.LineNumber) $name]($file#L$($hit.LineNumber))|$deps|"
}
foreach($decl in $decls){
  if(!$seen.Contains(($decl -replace '^#print axioms ','').Trim())){throw "Missing $decl"}
}
$build=Get-Content build.log -Tail 1
if($build -notmatch 'Build completed successfully'){throw $build}
$report+=@('',"Checked $n declarations, including both external results.")
$report | Set-Content FORMALIZATION_REPORT.md -Encoding utf8
Write-Host "$build Checked $n declarations."