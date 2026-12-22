# ZC-OS 2.0 Windows Graphical QEMU Launcher (x86-64 default, or ARM64)
# PowerShell-safe (no `&&`). Run from `projects\zc_os2\`.

param(
    [ValidateSet("x86_64", "arm64")]
    [string]$Arch = "x86_64"
)

$ErrorActionPreference = "Stop"
$ProjRoot = Split-Path -Parent $MyInvocation.MyCommand.Path

if ($Arch -eq "x86_64") {
    $Elf = Join-Path $ProjRoot "build\zcos_x86_64.elf"
    if (-not (Test-Path $Elf)) {
        Write-Host "Missing $Elf. Build it first with build_all.py or copy from Linux." -ForegroundColor Yellow
        exit 1
    }
    Write-Host "=== Launching ZC-OS 2.0 x86-64 (1024x768 Nuklear .zc + PS/2 Kbd/Mouse) ===" -ForegroundColor Cyan
    qemu-system-x86_64 -m 256M -vga std -serial stdio -no-reboot -kernel $Elf
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
} else {
    $Elf = Join-Path $ProjRoot "build\zcos_arm64.elf"
    if (-not (Test-Path $Elf)) {
        Write-Host "Missing $Elf. Build it first with build_all.py or copy from Linux." -ForegroundColor Yellow
        exit 1
    }
    Write-Host "=== Launching ZC-OS 2.0 ARM64 (1024x768 ramfb + Nuklear .zc + Virtio Input) ===" -ForegroundColor Cyan
    qemu-system-aarch64 -M virt -cpu cortex-a72 -m 256M -device ramfb -device virtio-keyboard-device -device virtio-tablet-device -serial stdio -no-reboot -kernel $Elf
    if ($LASTEXITCODE -ne 0) { exit $LASTEXITCODE }
}
