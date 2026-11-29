param([Parameter(Mandatory)][string]$ScratchParent)
$ScratchParent=(Resolve-Path -LiteralPath $ScratchParent).ProviderPath
$ErrorActionPreference='Stop'
$root=Join-Path $ScratchParent ('rename-'+[guid]::NewGuid().ToString('N'))
[void][IO.Directory]::CreateDirectory($root)
$oldTemp=$env:TEMP;$oldTmp=$env:TMP
$env:TEMP=$ScratchParent;$env:TMP=$ScratchParent
$phase='compile-api';$caseId='none';$caseFailure=$false
try {
Add-Type -TypeDefinition @"
using System;
using System.Runtime.InteropServices;
using Microsoft.Win32.SafeHandles;
using System.ComponentModel;
using System.Text;
public static class FreshRename {
 [DllImport("kernel32.dll",CharSet=CharSet.Unicode,SetLastError=true)] static extern SafeFileHandle CreateFile(string p,uint access,uint share,IntPtr sa,uint disp,uint flags,IntPtr template);
 [DllImport("kernel32.dll",SetLastError=true)] static extern bool GetFileInformationByHandleEx(SafeFileHandle f,int cls,[Out] byte[] data,uint len);
 [DllImport("ntdll.dll")] static extern int NtSetInformationFile(SafeFileHandle f,IntPtr ios,IntPtr data,uint len,int cls);
 [DllImport("ntdll.dll")] static extern uint RtlNtStatusToDosError(int status);
 public static SafeFileHandle Open(string p,uint access,uint share) {
    var h=CreateFile(p,access,share,IntPtr.Zero,3,0x02200000,IntPtr.Zero);
    if(h.IsInvalid) throw new Win32Exception(); return h;
 }
 public static string Id(SafeFileHandle h) {
    var b=new byte[24]; if(!GetFileInformationByHandleEx(h,18,b,24)) throw new Win32Exception();
    return Convert.ToBase64String(b);
 }
 public static uint Rename(SafeFileHandle f,SafeFileHandle to,string sourceLeaf,uint flags) {
    if(IntPtr.Size!=8) throw new Exception("Requires x64");
    var name=Encoding.Unicode.GetBytes(sourceLeaf); int size=20+name.Length;
    var b=Marshal.AllocHGlobal(size);var ios=Marshal.AllocHGlobal(16);
    try {
        Marshal.Copy(new byte[size],0,b,size);Marshal.Copy(new byte[16],0,ios,16);
        Marshal.WriteInt32(b,0,(int)flags);Marshal.WriteIntPtr(b,8,to.DangerousGetHandle());Marshal.WriteInt32(b,16,name.Length);
        Marshal.Copy(name,0,IntPtr.Add(b,20),name.Length);
        var st=NtSetInformationFile(f,ios,b,(uint)size,65);
        return st>=0 ? 0 : RtlNtStatusToDosError(st);
    } finally {Marshal.FreeHGlobal(ios);Marshal.FreeHGlobal(b);}
 }
}
"@
[Environment]::SetEnvironmentVariable('TEMP',$oldTemp,'Process')
[Environment]::SetEnvironmentVariable('TMP',$oldTmp,'Process')
$phase='archive'
$git=(Get-Command git.exe -CommandType Application | Select-Object -First 1).Source
$env:GIT_ALLOW_PROTOCOL='file';$env:GIT_CONFIG_NOSYSTEM='1';$env:GIT_CONFIG_GLOBAL='NUL';$env:GIT_TERMINAL_PROMPT='0'
function GitFixture { & $git @args; if($LASTEXITCODE){throw 'owned Git failed'} }
$checkout=Join-Path $root 'fixture'
[void][IO.Directory]::CreateDirectory($checkout)
$sourceBody=Join-Path $checkout 'library.w'
[IO.File]::WriteAllText($sourceBody,"fixture package exact source"+[char]10)
GitFixture init --quiet --template= --object-format=sha1 --initial-branch=fixture $checkout
GitFixture -C $checkout -c core.autocrlf=false add -- library.w
GitFixture -C $checkout -c user.name=Fixture -c user.email=fixture@example.invalid -c commit.gpgsign=false commit --quiet -m Fixture
$pin=GitFixture -C $checkout rev-parse HEAD
$oid=GitFixture -C $checkout rev-parse 'HEAD:library.w'
if($pin -cnotmatch '\A[a-f0-9]{40}\z' -or $oid -cnotmatch '\A[a-f0-9]{40}\z'){throw 'invalid Git objects'}
$archive=Join-Path $root 'fixture.zip'
GitFixture -C $checkout archive --format=zip "--output=$archive" $pin
Add-Type -AssemblyName System.IO.Compression
Add-Type -AssemblyName System.IO.Compression.FileSystem
$read=[uint32]2147483648
$attrs=[uint32]0x80
$rdAcl=[uint32]0x20000
$add=[uint32]6
$del=[uint32]0x10000
function Raw-Acl([string]$path) {
 $bytes=(Get-Acl -LiteralPath $path).GetSecurityDescriptorBinaryForm()
 [Security.AccessControl.RawSecurityDescriptor]::new($bytes,0)
}
function Compare-Acl($a,$b) {
 $owner=[int]($a.Owner -eq $b.Owner); $group=[int]($a.Group -eq $b.Group)
 $flags=[int]($a.ControlFlags -eq $b.ControlFlags -and $a.ResourceManagerControl -eq $b.ResourceManagerControl)
 $left=$a.DiscretionaryAcl;$right=$b.DiscretionaryAcl
 $aces=[int](($null -eq $left) -eq ($null -eq $right))
 if($aces -and $null -ne $left){
  $aces=[int]($left.Revision -eq $right.Revision -and $left.Count -eq $right.Count)
  for($i=0;$aces -and $i -lt $left.Count;$i++){
   $entryA=[byte[]]::new($left[$i].BinaryLength)
   $entryB=[byte[]]::new($right[$i].BinaryLength)
   $left[$i].GetBinaryForm($entryA,0);$right[$i].GetBinaryForm($entryB,0)
   $aces=[int]([Convert]::ToBase64String($entryA) -ceq [Convert]::ToBase64String($entryB))
  }
 }
 @($owner,$group,$flags,$aces)
}
foreach($flags in @([uint32]0)){
 $cells=,@($false,$false)
 if(!$flags){$cells+=,@($false,$true)}
 foreach($variant in $cells){
  $d=$variant[0];$incumbent=$variant[1]
  $caseId="$flags-$d-$incumbent";$phase='custody'
  $cell=Join-Path $root "$flags-$d-$incumbent"
  $from=Join-Path $cell 'source_parent\outer'
  $target=Join-Path $cell 'target'
  $published=Join-Path $target 'outer'
  $stagePolicy=[Security.AccessControl.DirectorySecurity]::new()
  $stagePolicy.SetSecurityDescriptorSddlForm('D:P(A;OICI;FA;;;OW)(A;OICI;FA;;;SY)')
  [void][IO.Directory]::CreateDirectory((Split-Path -Parent $from),$stagePolicy)
  [IO.Compression.ZipFile]::ExtractToDirectory($archive,$from)
  [void][IO.Directory]::CreateDirectory($target,$stagePolicy)
  $control=Join-Path $target 'natural_control'
  [void][IO.Directory]::CreateDirectory($control)
  [IO.File]::WriteAllBytes((Join-Path $control 'library.w'),[IO.File]::ReadAllBytes((Join-Path $from 'library.w')))
  $naturalDir=Raw-Acl $control
  $naturalLeaf=Raw-Acl (Join-Path $control 'library.w')
  $sourceDir=Raw-Acl $from
  $sourceLeaf=Raw-Acl (Join-Path $from 'library.w')
  $pins=Join-Path $target '.wosy-pins';[void][IO.Directory]::CreateDirectory($pins)
  $pinfile=Join-Path $pins 'receipt'
  [IO.File]::WriteAllText($pinfile,$pin)
  $pinHash=(Get-FileHash -LiteralPath $pinfile).Hash
  $contentHash=(Get-FileHash -LiteralPath (Join-Path $from 'library.w')).Hash
  if((GitFixture hash-object --no-filters -- (Join-Path $from 'library.w')) -cne $oid){throw 'stage differs from committed object'}
  if($incumbent){
   [void][IO.Directory]::CreateDirectory($published)
   [IO.File]::WriteAllText((Join-Path $published 'incumbent'),'leave untouched')
   $old=[FreshRename]::Open($published,$attrs,7)
   try{$oldId=[FreshRename]::Id($old)}finally{$old.Dispose()}
  }
  $targetAcl=(Get-Acl -LiteralPath $target).Sddl
  $access=$read -bor $rdAcl -bor $add -bor $attrs
  if($d){$access=$access -bor $del}
  $targetHandle=[FreshRename]::Open($target,$access,3)
  $pinHandle=[FreshRename]::Open($pins,($read -bor [uint32]2),7)
  $ancestor=[FreshRename]::Open((Split-Path -Parent $from),$attrs,7)
  $pinHandleId=[FreshRename]::Id($pinHandle);$ancestorId=[FreshRename]::Id($ancestor)
  $source=[FreshRename]::Open($from,($attrs -bor $del),7)
  try {
   $sourceId=[FreshRename]::Id($source);$targetId=[FreshRename]::Id($targetHandle)
   if($sourceId -ceq $targetId){throw 'unexpected alias'}
   $phase='rename'
   $code=[FreshRename]::Rename($source,$targetHandle,'outer',$flags)
   Write-Output "rename $caseId $code"
   $phase='id-held'
   if([FreshRename]::Id($source) -cne $sourceId -or [FreshRename]::Id($targetHandle) -cne $targetId){throw 'held identity changed'}
   if([FreshRename]::Id($pinHandle) -cne $pinHandleId -or [FreshRename]::Id($ancestor) -cne $ancestorId){throw 'pin/ancestor changed'}
  }finally{$source.Dispose();$targetHandle.Dispose();$pinHandle.Dispose();$ancestor.Dispose()}
  $phase='incumbent'
  if($incumbent){
   if($code -notin 80,183 -or [IO.File]::ReadAllText((Join-Path $published 'incumbent')) -cne 'leave untouched'){throw 'no-replace overwrote incumbent or returned unexpected error'}
   $old=[FreshRename]::Open($published,$attrs,7)
   try{if([FreshRename]::Id($old) -cne $oldId){throw 'incumbent identity changed'}}finally{$old.Dispose()}
  }
  $phase='namespace'
  if($code -eq 0){$chosen=$published;$absent=$from}else{$chosen=$from;$absent=$published}
  $sourcePresent=[int](Test-Path -LiteralPath $from -PathType Container)
  $targetPresent=[int](Test-Path -LiteralPath $published -PathType Container)
  Write-Output "presence $caseId $sourcePresent $targetPresent"
  if(!(Test-Path -LiteralPath $chosen -PathType Container) -or (!$incumbent -and (Test-Path -LiteralPath $absent))){throw 'namespace'}
  $phase='tree-shape'
  $count=@(Get-ChildItem -LiteralPath $chosen -Force).Count
  Write-Output "cardinality $caseId $([Math]::Min($count,2))"
  if($count -ne 1){throw 'unexpected cardinality'}
  $phase='git-bytes'
  if((Get-FileHash -LiteralPath (Join-Path $chosen 'library.w')).Hash -cne $contentHash){throw 'committed bytes'}
  $phase='pin-bytes'
  if((Get-FileHash -LiteralPath $pinfile).Hash -cne $pinHash){throw 'pin bytes'}
  $phase='acl-source'
  $dirPolicy=Raw-Acl $chosen
  $leafPolicy=Raw-Acl (Join-Path $chosen 'library.w')
  $rootDiff=@(Compare-Acl $dirPolicy $sourceDir)+@(Compare-Acl $dirPolicy $naturalDir)
  $leafDiff=@(Compare-Acl $leafPolicy $sourceLeaf)+@(Compare-Acl $leafPolicy $naturalLeaf)
  Write-Output "acl-root $caseId $($rootDiff -join ' ')"
  Write-Output "acl-leaf $caseId $($leafDiff -join ' ')"
  if($rootDiff -contains 0 -or $leafDiff -contains 0){throw 'descriptor equality'}
  $phase='acl-target'
  if((Get-Acl -LiteralPath $target).Sddl -cne $targetAcl){throw 'target ACL'}
  $phase='id-reopen'
  $a=[FreshRename]::Open($chosen,$attrs,7);$b=[FreshRename]::Open($target,$attrs,7)
  try{if([FreshRename]::Id($a) -cne $sourceId -or [FreshRename]::Id($b) -cne $targetId){throw 'reopened identity differs'}}finally{$a.Dispose();$b.Dispose()}
  Write-Output "verified $caseId"
 }
}
}catch{
 $caseFailure=$true
 Write-Output "failed $phase $caseId"
 throw "WOSY-CANARY $phase $caseId"
}finally{
 [Environment]::SetEnvironmentVariable('TEMP',$oldTemp,'Process')
 [Environment]::SetEnvironmentVariable('TMP',$oldTmp,'Process')
 try {
 if((Split-Path -Parent $root) -cne $ScratchParent -or (Split-Path -Leaf $root) -cnotmatch '^rename-[a-f0-9]{32}$' -or ((Get-Item -LiteralPath $root).Attributes -band [IO.FileAttributes]::ReparsePoint)){throw 'scratch custody'}
 Remove-Item -LiteralPath $root -Recurse -Force
 if(Test-Path -LiteralPath $root){throw 'probe cleanup incomplete'}
 Write-Output 'probe-cleanup ok'
 }catch{
  Write-Output 'probe-cleanup failed'
  if(!$caseFailure){throw 'WOSY-CANARY cleanup none'}
 }
}
