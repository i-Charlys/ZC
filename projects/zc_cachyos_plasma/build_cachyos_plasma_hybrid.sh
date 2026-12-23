#!/usr/bin/env bash
set -euo pipefail

# Reproducible build script for a real Arch / CachyOS x86-64 workstation:
#   1. Builds CachyOS/linux 6.12/cachy with ZC's Kbuild drop-in wrapper (`bin/zc-kbuild-cc`)
#   2. Emits an Anneal-style verification receipt (`proven` / `assumed` / `unverified`)
#   3. Compiles and selftests the ZC Wayland/Plasma hybrid supervisor
#   4. Prints the safe manual step to launch KDE Plasma 6 Wayland (never modifies /boot automatically)

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ZC_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
WRAPPER="${ZC_ROOT}/bin/zc-kbuild-cc"
LINUX_DIR="${LINUX_DIR:-${PWD}/linux-cachyos-6.12}"
OUT_DIR="${OUT_DIR:-${SCRIPT_DIR}/build}"
ALLOWLIST="${ZC_ALLOWLIST:-lib/math/gcd.c,lib/bsearch.c,lib/sort.c,lib/hexdump.c,lib/string.c,lib/rbtree.c,lib/crc32.c,lib/kfifo.c,lib/hweight.c}"

mkdir -p "${OUT_DIR}"

echo "[1/4] Verifying ZC Plasma supervisor (.zc -> C11 + selftest)..."
"${ZC_ROOT}/bin/zc" fmt --check "${SCRIPT_DIR}/zc_plasma_supervisor.zc"
"${ZC_ROOT}/bin/zc" --strict-syntax --emit-lib --emit-c "${OUT_DIR}/zc_plasma_supervisor_gen.c" "${SCRIPT_DIR}/zc_plasma_supervisor.zc"
"${CC:-gcc}" -std=c11 -O3 -UNDEBUG -Wall -Wextra -Werror \
  -I"${ZC_ROOT}/csrc" \
  -DZC_PLASMA_GEN_HEADER="\"${OUT_DIR}/zc_plasma_supervisor_gen.c\"" \
  "${SCRIPT_DIR}/zc_plasma_supervisor_test.c" \
  -o "${OUT_DIR}/zc_plasma_supervisor_test"
"${OUT_DIR}/zc_plasma_supervisor_test"

if [[ ! -f "${LINUX_DIR}/Makefile" ]]; then
  echo "[2/4] LINUX_DIR=${LINUX_DIR} not found; clone CachyOS/linux 6.12/cachy first:"
  echo "      git clone --depth 1 --branch 6.12/cachy https://github.com/CachyOS/linux.git ${LINUX_DIR}"
  exit 0
fi

echo "[2/4] Building CachyOS/linux 6.12/cachy with CC=${WRAPPER} REAL_CC=${REAL_CC:-gcc}..."
TELEMETRY="${OUT_DIR}/zc_kbuild_telemetry.jsonl"
rm -f "${TELEMETRY}"
ZC_ALLOWLIST="${ALLOWLIST}" \
ZC_STRICT_CI="${ZC_STRICT_CI:-0}" \
ZC_KBUILD_LOG="${TELEMETRY}" \
  make -C "${LINUX_DIR}" -j"$(nproc)" \
    CC="${WRAPPER}" \
    REAL_CC="${REAL_CC:-gcc}" \
    bzImage

echo "[3/4] Generating Anneal-style verification receipt..."
"${ZC_ROOT}/bin/zc" verify \
  --receipt "${OUT_DIR}/cachyos_hybrid_receipt.json" \
  --md-out "${OUT_DIR}/cachyos_hybrid_receipt.md" \
  --kbuild-log "${TELEMETRY}" \
  --target x86_64-unknown-linux-gnu \
  --flags="-O3 -mcmodel=kernel -mno-sse -mno-avx" \
  --input "${SCRIPT_DIR}/zc_plasma_supervisor.zc"

echo "[4/4] Done. Manual install & Plasma 6 Wayland launch (nothing in /boot was modified):"
echo "  - Kernel image : ${LINUX_DIR}/arch/x86/boot/bzImage"
echo "  - Receipt      : ${OUT_DIR}/cachyos_hybrid_receipt.md"
echo "  - Plasma 6     : startplasma-wayland  (KDE Plasma 6 / Qt 6 / Mesa stay unmodified in userspace)"
