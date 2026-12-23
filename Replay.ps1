param([Parameter(Mandatory=$true)][string]$DependencyProject,
      [string]$Resume)
$ErrorActionPreference='Stop'
$repo=$PSScriptRoot
$deps=(Resolve-Path -LiteralPath $DependencyProject).Path
$packageRoot=Join-Path $deps '.lake\packages'
$mathlib=Join-Path $packageRoot 'mathlib'
$pin='c5ea00351c28e24afc9f0f84379aa41082b1188f'
$sha=git -C $mathlib rev-parse HEAD
if ($LASTEXITCODE -ne 0 -or $sha -ne $pin) { throw "Mathlib HEAD must match $pin" }
$buildRoot=Join-Path $repo '.clean-replay'
if($Resume){
  if($Resume -notmatch '^\d{8}-\d{6}-\d{3}$'){throw 'Resume only by an existing local replay directory name'}
  $out=(Resolve-Path -LiteralPath (Join-Path $buildRoot $Resume)).Path
} else {
  $out=Join-Path $buildRoot ([DateTime]::UtcNow.ToString('yyyyMMdd-HHmmss-fff'))
  New-Item -ItemType Directory -Path $out -Force | Out-Null
}
$depLibs=Get-ChildItem -LiteralPath $packageRoot -Directory | % { Join-Path $_.FullName '.lake\build\lib\lean' } | ? { Test-Path -LiteralPath $_ }
$oldLeanPath=$env:LEAN_PATH
$env:LEAN_PATH=(@($out)+@($depLibs)) -join [IO.Path]::PathSeparator
Push-Location $repo
try {
  $status=Join-Path $out 'status.txt'
  $passed=@{}
  if($Resume) {
    foreach($line in (Get-Content -LiteralPath $status)){
      if($line -match '^PASS (\w+) ([0-9A-F]{64})$'){
        $n=$Matches[1]; $hash=$Matches[2]
        if ((Get-FileHash -LiteralPath (Join-Path $out "$n.olean")).Hash -ne $hash){ throw "Fresh artifact changed: $n" }
        if ($passed.ContainsKey($n)){throw "Duplicate PASS: $n"}
        $passed[$n]=$hash
      }
    }
    "RESUME verified $($passed.Count) already built objects in this same clean directory" | Add-Content -LiteralPath $status
  } else {
    $v=lean --version
    if($v -notmatch 'version 4\.30\.0[, ]'){throw "Expected Lean 4.30.0: $v"}
    "toolchain=$v; mathlib=$sha; fresh=$out" | Set-Content -LiteralPath $status
  }
  $rows=@(Import-Csv -LiteralPath (Join-Path $repo 'R39-FinalB-source-manifest.csv'))
  if($rows.Count -ne 143) { throw 'Expected exactly 143 modules' }
  $index=@{}; $edges=@{}
  foreach($r in $rows) {
    $n=$r.module
    $src=Join-Path $repo "$n.lean"
    if((Get-FileHash -LiteralPath $src).Hash -ne $r.source_sha256){ throw "Source mismatch $src" }
    $index[$n]=$r
    $edges[$n]=@(
      Select-String -LiteralPath $src -Pattern '^\s*(?:(?:public|private|meta)\s+)*import\s+(.+)' |
      ForEach-Object {
        $payload=$_.Matches[0].Groups[1].Value -replace '\s*(--|/-).*$',''
        $payload.Split(' ',[StringSplitOptions]::RemoveEmptyEntries) | Where-Object { $_ -match '^R39[A-Za-z0-9]+$' }
      } | Sort-Object -Unique
    )
  }
  $visiting=@{}; $done=@{}; $order=[System.Collections.Generic.List[string]]::new()
  function Visit([string]$n) {
    if($done.ContainsKey($n)){ return }
    if($visiting.ContainsKey($n)){ throw "Cycle in local imports at $n" }
    if(-not $index.ContainsKey($n)){throw "Missing manifest dependency $n"}
    $visiting[$n]=$true
    foreach($p in $edges[$n]) { Visit $p }
    $visiting.Remove($n) | Out-Null
    $done[$n]=$true; $order.Add($n)
  }
  Visit 'R39ActualNo36'
  if($order.Count -ne 143) { throw "Detected closure has $($order.Count), expected 143" }
  $order | Set-Content -LiteralPath (Join-Path $out 'topological-order.txt')
  foreach($n in $order) {
    if($passed.ContainsKey($n)){continue}
    $src=Join-Path $repo "$n.lean"
    $o=Join-Path $out "$n.olean"
    $log=Join-Path $out "$n.log"
    if (Test-Path -LiteralPath $log) {
      Copy-Item -LiteralPath $log -Destination (Join-Path $out "$n.pre-resume.log")
    }
    & lean -j1 -M2300 "--root=$repo" -o $o $src > $log 2>&1
    $rc=$LASTEXITCODE
    if($rc -ne 0 -or -not (Test-Path -LiteralPath $o)) { throw "Failed $n, exit=$rc, log=$log" }
    "PASS $n $((Get-FileHash -LiteralPath $o).Hash)" | Add-Content -LiteralPath $status
  }
  "COMPLETE 143 $out" | Tee-Object -FilePath (Join-Path $out 'complete.txt')
} finally {
  Pop-Location
  $env:LEAN_PATH=$oldLeanPath
}

