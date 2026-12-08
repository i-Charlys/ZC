[CmdletBinding()]
param(
    [string]$Prefix = $(if ($env:ZC_PREFIX) { $env:ZC_PREFIX } else { Join-Path $env:LOCALAPPDATA "zc" }),
    [switch]$VsCode,
    [switch]$SkipDoctor,
    [switch]$AddToPath
)

$ErrorActionPreference = "Stop"

$ScriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$RepoRoot = Split-Path -Parent $ScriptDir

$PythonExe = $null
$PythonArgs = @()
if (Get-Command python -ErrorAction SilentlyContinue) {
    $PythonExe = "python"
} elseif (Get-Command py -ErrorAction SilentlyContinue) {
    $PythonExe = "py"
    $PythonArgs = @("-3")
} else {
    Write-Error "Python 3 (>= 3.8) is required to install and run ZC. Install Python from https://www.python.org/downloads/ or via winget install Python.Python.3.12"
    exit 1
}

$PkgScript = Join-Path $RepoRoot "scripts\package_zc.py"
& $PythonExe @PythonArgs -B $PkgScript --prefix $Prefix
if ($LASTEXITCODE -ne 0) {
    exit $LASTEXITCODE
}

$BinDir = Join-Path $Prefix "bin"
$ZcCmd = Join-Path $BinDir "zc.cmd"

if ($VsCode) {
    $VsCodeRoot = Join-Path $HOME ".vscode\extensions"
    New-Item -ItemType Directory -Force -Path $VsCodeRoot | Out-Null
    $VsCodeDst = Join-Path $VsCodeRoot "zc-lang"
    $VsCodeSrc = Join-Path $Prefix "editors\vscode-zc"
    if (-not (Test-Path $VsCodeSrc)) {
        $VsCodeSrc = Join-Path $RepoRoot "editors\vscode-zc"
    }
    if (Test-Path $VsCodeDst) {
        Remove-Item -Recurse -Force $VsCodeDst
    }
    Copy-Item -Recurse -Force $VsCodeSrc $VsCodeDst
    Write-Host "Installed VS Code extension to $VsCodeDst"
}

$UserPath = [Environment]::GetEnvironmentVariable("Path", "User")
$PathEntries = if ($UserPath) { $UserPath -split ";" } else { @() }
if ($PathEntries -notcontains $BinDir) {
    if ($AddToPath) {
        $NewPath = if ($UserPath) { "$UserPath;$BinDir" } else { $BinDir }
        [Environment]::SetEnvironmentVariable("Path", $NewPath, "User")
        Write-Host "Added $BinDir to User PATH (restart your terminal to take effect)."
    } else {
        Write-Host ""
        Write-Host "Note: $BinDir is not in your User PATH."
        Write-Host "Re-run with -AddToPath or add it manually:"
        Write-Host "  `$env:PATH = `"$BinDir;`$env:PATH`""
    }
}

if (-not $SkipDoctor) {
    Write-Host ""
    & $ZcCmd doctor
    if ($LASTEXITCODE -ne 0) {
        exit $LASTEXITCODE
    }
}
