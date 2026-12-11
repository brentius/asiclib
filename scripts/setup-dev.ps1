param(
    [string] $CadArchive
)

$ErrorActionPreference = 'Stop'
$repoRoot = Split-Path -Parent $PSScriptRoot
$cadVersion = '20261022' # Matches the pinned OSS CAD Suite in .github/workflows/ci.yml.
$cadRelease = '2026-10-22'
$cadAsset = "oss-cad-suite-windows-x64-$cadVersion.tgz"
$cadHash = '35fe136df7fd863d347379272a7aed7274d65b3ca5b6f45f300af7ff02435c7e'
$elanVersion = 'v4.2.4'
$elanAsset = 'elan-x86_64-pc-windows-msvc.zip'
$elanHash = 'fad2e980a191c15884cc1d80d170ffc5fa84f3774541020145b66d1a644c6111'

function Invoke-Checked([string] $Program, [string[]] $Arguments) {
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) {
        throw "$Program exited with code $LASTEXITCODE."
    }
}

function Get-VerifiedDownload([string] $Url, [string] $File, [string] $Hash) {
    Invoke-Checked "$env:SystemRoot\System32\curl.exe" @(
        '--fail', '--location', '--retry', '3', '--output', $File, $Url
    )
    Confirm-Hash $File $Hash
}

function Confirm-Hash([string] $File, [string] $Hash) {
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $File).Hash -ne $Hash) {
        throw "SHA-256 mismatch for $File."
    }
}

function Confirm-CadTools([string] $Root) {
    foreach ($tool in @('yosys', 'yosys-abc', 'iverilog', 'vvp', 'pono')) {
        if (-not (Test-Path -LiteralPath (Join-Path $Root "bin/$tool.exe") -PathType Leaf)) {
            throw "Missing $tool.exe under $Root. Set ASICLIB_OSS_CAD to a complete OSS CAD Suite."
        }
    }
}

if ($env:PROCESSOR_ARCHITECTURE -ne 'AMD64' -or -not $env:SystemRoot) {
    throw 'Run this script from 64-bit PowerShell on Windows x64. See docs/DEVELOPMENT.md for other platforms.'
}

$python = (Get-Command python.exe -CommandType Application -ErrorAction SilentlyContinue |
    Select-Object -First 1).Source
if (-not $python) {
    throw 'Install Python 3.11 or newer and make python.exe available on PATH.'
}
Invoke-Checked $python @('-c', 'import sys; sys.exit(0 if sys.version_info >= (3, 11) else ''Python 3.11 or newer is required.'')')

$cadRoot = if ($env:ASICLIB_OSS_CAD) { $env:ASICLIB_OSS_CAD } else { Join-Path $HOME 'tools/oss-cad-suite' }
$cadRoot = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($cadRoot)
$elanRoot = if ($env:ELAN_HOME) { $env:ELAN_HOME } else { Join-Path $HOME '.elan' }
$elanBin = Join-Path $elanRoot 'bin'
$lake = Join-Path $elanBin 'lake.exe'
if ($CadArchive) {
    $CadArchive = (Get-Item -LiteralPath $CadArchive).FullName
}

$savedPath = $env:Path
$savedCadRoot = $env:ASICLIB_OSS_CAD
$staging = $null
Push-Location -LiteralPath $repoRoot
try {
    if (-not (Test-Path -LiteralPath $cadRoot) -or -not (Test-Path -LiteralPath $lake -PathType Leaf)) {
        $toolsDir = Split-Path -Parent $cadRoot
        $stagingName = ".asiclib-setup-$([guid]::NewGuid().ToString('N'))"
        $staging = Join-Path $toolsDir $stagingName
        New-Item -ItemType Directory -Path $staging | Out-Null
    }

    if (-not (Test-Path -LiteralPath $cadRoot)) {
        if ($CadArchive) {
            Confirm-Hash $CadArchive $cadHash
        } else {
            $CadArchive = Join-Path $staging $cadAsset
            Get-VerifiedDownload "https://github.com/YosysHQ/oss-cad-suite-build/releases/download/$cadRelease/$cadAsset" $CadArchive $cadHash
        }
        Write-Host "Extracting OSS CAD Suite $cadRelease..."
        Invoke-Checked "$env:SystemRoot\System32\tar.exe" @('-xf', $CadArchive, '-C', $staging)
        $extracted = Join-Path $staging 'oss-cad-suite'
        Confirm-CadTools $extracted
        [System.IO.Directory]::Move($extracted, $cadRoot)
    }
    Confirm-CadTools $cadRoot

    if (-not (Test-Path -LiteralPath $lake -PathType Leaf)) {
        $elanZip = Join-Path $staging $elanAsset
        Get-VerifiedDownload "https://github.com/leanprover/elan/releases/download/$elanVersion/$elanAsset" $elanZip $elanHash
        Expand-Archive -LiteralPath $elanZip -DestinationPath $staging
        Invoke-Checked (Join-Path $staging 'elan-init.exe') @('-y', '--no-modify-path', '--default-toolchain', 'none')
    }

    $env:ASICLIB_OSS_CAD = $cadRoot
    $env:Path = "$elanBin;$cadRoot\bin;$cadRoot\lib;$env:Path"
    $venvPython = Join-Path $repoRoot '.venv/Scripts/python.exe'
    if (-not (Test-Path -LiteralPath $venvPython -PathType Leaf)) {
        Invoke-Checked $python @('-m', 'venv', '.venv')
    }
    Invoke-Checked $venvPython @('-m', 'pip', 'install', '-e', '.[test,lint]')
    Invoke-Checked $lake @('build')
    Invoke-Checked (Join-Path $repoRoot '.venv/Scripts/asiclib.exe') @('doctor')

    Write-Host 'Development setup complete. Run .\.venv\Scripts\python.exe -m pytest -q -ra.'
} finally {
    Pop-Location
    $env:Path = $savedPath
    $env:ASICLIB_OSS_CAD = $savedCadRoot
    if ($staging -and (Test-Path -LiteralPath $staging -PathType Container)) {
        $resolvedStaging = (Resolve-Path -LiteralPath $staging).ProviderPath
        $resolvedTools = (Resolve-Path -LiteralPath $toolsDir).ProviderPath
        if ($resolvedStaging -eq (Join-Path $resolvedTools $stagingName)) {
            Remove-Item -LiteralPath $resolvedStaging -Recurse -Force
        }
    }
}
