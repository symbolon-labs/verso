#!/usr/bin/env bash
# Hermetic cross-compilation of static Linux `verso` binaries from macOS (or Linux)
# using Zig's bundled musl libc + LLD linker (`zig cc`), with zero Docker and zero cargo-zigbuild.
#
# Usage:
#   ./scripts/cross_linux.sh                  # builds x86_64-unknown-linux-musl
#   ./scripts/cross_linux.sh aarch64          # builds aarch64-unknown-linux-musl
#   ./scripts/cross_linux.sh all              # builds both x86_64 and aarch64

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
VERSO_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

if ! command -v zig >/dev/null 2>&1; then
    echo "error: 'zig' not found on PATH (install via 'brew install zig')" >&2
    exit 1
fi
if ! command -v rustup >/dev/null 2>&1; then
    echo "error: 'rustup' not found on PATH" >&2
    exit 1
fi

ARCH_ARG="${1:-x86_64}"
TARGETS=()
case "${ARCH_ARG}" in
    x86_64|amd64) TARGETS=("x86_64") ;;
    aarch64|arm64) TARGETS=("aarch64") ;;
    all) TARGETS=("x86_64" "aarch64") ;;
    *)
        echo "usage: $0 [x86_64|aarch64|all]" >&2
        exit 2
        ;;
esac

WRAP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verso-zig-cc.XXXXXX")"
trap 'rm -rf "${WRAP_DIR}"' EXIT

build_target() {
    local arch="$1"
    local rust_target="${arch}-unknown-linux-musl"
    local zig_target="${arch}-linux-musl"
    local env_upper
    env_upper="$(echo "${rust_target}" | tr '[:lower:]-' '[:upper:]_')"

    if ! rustup target list --installed | grep -qx "${rust_target}"; then
        echo "[cross] installing rustup target ${rust_target}..."
        rustup target add "${rust_target}"
    fi

    local linker="${WRAP_DIR}/zig-cc-${arch}"
    cat > "${linker}" <<EOF
#!/usr/bin/env bash
args=()
for a in "\$@"; do
    case "\$a" in
        -Wl,--fix-cortex-a53-843419|-Wl,-O1) continue ;;
        *) args+=("\$a") ;;
    esac
done
exec zig cc -target ${zig_target} "\${args[@]}"
EOF
    chmod +x "${linker}"

    echo "[cross] building verso (${rust_target}) via zig cc -target ${zig_target}..."
    (
        cd "${VERSO_DIR}"
        export "CARGO_TARGET_${env_upper}_LINKER=${linker}"
        export "RUSTFLAGS=-C target-feature=+crt-static -C link-self-contained=no -C link-arg=-s"
        cargo build --release --target "${rust_target}"
    )

    local bin="${VERSO_DIR}/target/${rust_target}/release/verso"
    ls -lh "${bin}"
    file "${bin}"
}

for arch in "${TARGETS[@]}"; do
    build_target "${arch}"
done
