param(
    [ValidateSet("plasma", "zc-shell")]
    [string]$Mode = "plasma",
    [switch]$UseZcKernel,
    [string]$IsoPath = "",
    [int]$MemoryMB = 4096,
    [int]$Cpus = 4,
    [switch]$DownloadIso
)

$ErrorActionPreference = "Stop"
$DistDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$BzImage = Join-Path $DistDir "bzImage"
$Initrd  = Join-Path $DistDir "initramfs_zc_shell.cpio.gz"

if (-not $IsoPath) {
    $IsoPath = Join-Path $DistDir "cachyos-desktop-linux.iso"
}

$Qemu = Get-Command qemu-system-x86_64 -ErrorAction SilentlyContinue
if (-not $Qemu) {
    Write-Host "qemu-system-x86_64 introuvable. Installe QEMU (ex: winget install SoftwareFreedomConservancy.QEMU)." -ForegroundColor Red
    exit 1
}

# Active WHPX si disponible sur Windows, sinon bascule sur TCG
$Accel = "tcg"
$HelpOut = & $Qemu.Source -accel help 2>&1 | Out-String
if ($HelpOut -match "whpx") {
    $Accel = "whpx,kernel-irqchip=off"
}

if ($Mode -eq "zc-shell") {
    if (-not (Test-Path $BzImage) -or -not (Test-Path $Initrd)) {
        Write-Host "bzImage ou initramfs_zc_shell.cpio.gz absent de $DistDir" -ForegroundColor Red
        exit 1
    }
    Write-Host "Boot CachyOS 6.12/cachy hybride ZC -> shell interactif + zc_plasma_supervisor..." -ForegroundColor Cyan
    & $Qemu.Source `
        -machine q35 -accel $Accel -cpu qemu64 -m 1024 -smp $Cpus `
        -kernel $BzImage -initrd $Initrd `
        -nographic -no-reboot `
        -append "console=ttyS0 earlyprintk=serial"
    exit $LASTEXITCODE
}

if (-not (Test-Path $IsoPath)) {
    $IsoPage = "https://cachyos.org/download/"
    if ($DownloadIso) {
        Write-Host "Telechargement depuis la page officielle CachyOS requis (URL de release dynamique): $IsoPage" -ForegroundColor Yellow
        Start-Process $IsoPage
        exit 0
    }
    Write-Host "ISO CachyOS Desktop (KDE Plasma 6) absente: $IsoPath" -ForegroundColor Yellow
    Write-Host "1) Telecharge 'CachyOS Desktop Edition' (KDE Plasma) sur: $IsoPage"
    Write-Host "2) Place le fichier en tant que: $IsoPath"
    Write-Host "3) Relance: .\launch_cachyos_plasma_qemu.ps1 -Mode plasma"
    Write-Host "Ou lance tout de suite le noyau hybride ZC sans ISO: .\launch_cachyos_plasma_qemu.ps1 -Mode zc-shell"
    exit 1
}

$ArgsList = @(
    "-machine", "q35",
    "-accel", $Accel,
    "-cpu", "max",
    "-m", "$MemoryMB",
    "-smp", "$Cpus",
    "-device", "virtio-vga",
    "-display", "sdl",
    "-usb", "-device", "usb-tablet",
    "-net", "nic,model=virtio", "-net", "user",
    "-cdrom", $IsoPath,
    "-boot", "d"
)

if ($UseZcKernel) {
    if (-not (Test-Path $BzImage)) {
        Write-Host "bzImage absent: $BzImage" -ForegroundColor Red
        exit 1
    }
    Write-Host "Note: le Live ISO CachyOS officiel contient son propre initramfs; lancement standard du Live ISO avec virtio-gpu." -ForegroundColor Yellow
    Write-Host "Pour booter directement le noyau hybride ZC: .\launch_cachyos_plasma_qemu.ps1 -Mode zc-shell" -ForegroundColor Yellow
}

Write-Host "Lancement de CachyOS Desktop (KDE Plasma 6) dans QEMU ($Accel, ${MemoryMB} MiB, $Cpus vCPU)..." -ForegroundColor Cyan
& $Qemu.Source @ArgsList
exit $LASTEXITCODE
