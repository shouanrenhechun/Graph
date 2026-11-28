$ErrorActionPreference = 'Stop'
Push-Location $PSScriptRoot
try {
    $workspaceLeanBin = Join-Path $PSScriptRoot '../../lean-environment/lean-4.35.0-rc3-windows/bin'
    if (Test-Path -LiteralPath (Join-Path $workspaceLeanBin 'lake.exe')) {
        $env:PATH = (Resolve-Path $workspaceLeanBin).Path + ';' + $env:PATH
    }
    & lake build
    if ($LASTEXITCODE -ne 0) { throw 'Lean build failed.' }
    & lake env lean Audit.lean
    if ($LASTEXITCODE -ne 0) { throw 'Axiom audit failed.' }
}
finally {
    Pop-Location
}
