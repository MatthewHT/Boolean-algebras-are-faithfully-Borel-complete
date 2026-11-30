# Compile fresh copies of the independent reference, the proof, and the checker.
[CmdletBinding()]
param(
    [string] $Candidate = (Join-Path $PSScriptRoot 'FaithfulBorel436.lean'),
    [string] $Lean = 'lean'
)
$ErrorActionPreference = 'Stop'
$compiler = (Get-Command -Name $Lean -CommandType Application -ErrorAction Stop).Source
$scratch = [IO.Directory]::CreateDirectory((Join-Path ([IO.Path]::GetTempPath()) ([Guid]::NewGuid().ToString('N')))).FullName
$oldSearch = $env:LEAN_PATH
$oldToolchain = $env:ELAN_TOOLCHAIN
$pushed = $false
try {
    $env:ELAN_TOOLCHAIN = 'leanprover/lean4:v4.36.0'
    $env:LEAN_PATH = $scratch
    $version = & $compiler --version
    if ($LASTEXITCODE -ne 0 -or "$version" -notmatch 'version 4\.36\.0(?:,|\s|\))') {
        throw "Expected Lean 4.36.0. Received $version"
    }
    Copy-Item -LiteralPath $Candidate -Destination (Join-Path $scratch 'FaithfulBorel436.lean')
    foreach ($name in @('BooleanAlgebrasFaithfullyBorelComplete', 'ComparatorChallenge')) {
        Copy-Item -LiteralPath (Join-Path $PSScriptRoot "$name.lean") -Destination $scratch
    }
    Push-Location -LiteralPath $scratch
    $pushed = $true
    foreach ($name in @('FaithfulBorel436', 'BooleanAlgebrasFaithfullyBorelComplete', 'ComparatorChallenge')) {
        & $compiler -o "$name.olean" "$name.lean"
        if ($LASTEXITCODE -ne 0) { throw "Lean rejected $name." }
    }
    Write-Output "Lean 4.36.0 verified the challenge and the theorem for all model classes."
} finally {
    if ($pushed) { Pop-Location }
    $env:LEAN_PATH = $oldSearch
    $env:ELAN_TOOLCHAIN = $oldToolchain
    foreach ($name in @('FaithfulBorel436', 'BooleanAlgebrasFaithfullyBorelComplete', 'ComparatorChallenge')) {
        foreach ($ext in @('lean','olean')) {
            [IO.File]::Delete((Join-Path $scratch "$name.$ext"))
        }
    }
    if (-not (Get-ChildItem -LiteralPath $scratch -Force)) { [IO.Directory]::Delete($scratch) }
}
