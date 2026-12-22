# ZC-OS 1.0 Windows Launcher (QEMU ARM64 bare-metal + Anomaly Rune Desktop UI)
# Note: PowerShell-safe (no `&&`). Run from `projects/zc_os/`.

param(
    [ValidateSet("all", "qemu", "rune")]
    [string]$Mode = "all",
    [string]$Snap = ""
)

$ErrorActionPreference = "Stop"
$ProjRoot = Split-Path -Parent $MyInvocation.MyCommand.Path
$ElfPath = Join-Path $ProjRoot "build\zcos_kernel.elf"
$BuildHostPy = Join-Path $ProjRoot "build_host.py"

function Get-PythonCommand {
    if (Get-Command python -ErrorAction SilentlyContinue) {
        return @("python")
    }
    if (Get-Command py -ErrorAction SilentlyContinue) {
        return @("py", "-3")
    }
    Write-Host "Python 3 not found on PATH. Install Python 3 and retry." -ForegroundColor Red
    exit 1
}

if ($Mode -eq "qemu" -or $Mode -eq "all") {
    Write-Host "=== Booting ZC-OS 1.0 ARM64 Bare-Metal on QEMU ===" -ForegroundColor Cyan
    if (-not (Test-Path $ElfPath)) {
        Write-Host "Missing $ElfPath. Build it on Linux (aarch64-linux-gnu-gcc/g++) or copy it into projects\zc_os\build\." -ForegroundColor Yellow
        exit 1
    }
    qemu-system-aarch64 -M virt -cpu cortex-a72 -m 128M -nographic -serial stdio -monitor none -no-reboot -kernel $ElfPath
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}

if ($Mode -eq "rune" -or $Mode -eq "all") {
    Write-Host "=== Building ZC-OS 1.0 Host Kernel Archive ===" -ForegroundColor Cyan
    $PyCmd = Get-PythonCommand
    if ($PyCmd.Length -gt 1) {
        & $PyCmd[0] $PyCmd[1] $BuildHostPy
    } else {
        & $PyCmd[0] $BuildHostPy
    }
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }

    Write-Host "=== Launching ZC-OS 1.0 Native Desktop (Anomaly Rune) ===" -ForegroundColor Cyan
    Push-Location (Join-Path $ProjRoot "ui_rune")
    try {
        if ($Snap -ne "") {
            cargo run --release -- --snap $Snap
        } else {
            cargo run --release
        }
        if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
    } finally {
        Pop-Location
    }
}
