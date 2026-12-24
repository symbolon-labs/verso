#!/bin/sh
# Verified one-command installer for verso (Symbolon Labs)
# Usage: curl -fsSL https://symbolonlabs.com/verso/install.sh | sh
# Options:
#   VERSO_VERSION=v0.8.1            Release tag (default: v0.8.1)
#   VERSO_INSTALL_DIR=~/.local/bin  Destination directory

set -eu

REPO="symbolon-labs/verso"
VERSION="${VERSO_VERSION:-v0.8.1}"
INSTALL_DIR="${VERSO_INSTALL_DIR:-$HOME/.local/bin}"

OS="$(uname -s)"
ARCH="$(uname -m)"

ASSET=""
case "$OS/$ARCH" in
  Darwin/arm64|Darwin/aarch64)
    ASSET="verso-aarch64-apple-darwin"
    ;;
  Linux/x86_64|Linux/amd64)
    ASSET="verso-x86_64-unknown-linux-musl"
    ;;
  Linux/aarch64|Linux/arm64)
    ASSET="verso-aarch64-unknown-linux-musl"
    ;;
  *)
    echo "verso: no prebuilt binary for $OS/$ARCH." >&2
    echo "Build from source (zero external Rust dependencies):" >&2
    echo "  cargo install --git https://github.com/$REPO --tag $VERSION" >&2
    exit 1
    ;;
esac

BASE_URL="https://github.com/$REPO/releases/download/$VERSION"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verso-install.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT INT TERM

echo "Downloading $ASSET ($VERSION)..."
curl -fsSL "$BASE_URL/$ASSET" -o "$TMP_DIR/$ASSET"
curl -fsSL "$BASE_URL/checksums.txt" -o "$TMP_DIR/checksums.txt"

EXPECTED="$(awk -v f="$ASSET" '$2 == f { print $1 }' "$TMP_DIR/checksums.txt")"
if [ -z "$EXPECTED" ]; then
  echo "verso: checksum entry for $ASSET missing in checksums.txt" >&2
  exit 1
fi

if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL="$(sha256sum "$TMP_DIR/$ASSET" | awk '{ print $1 }')"
elif command -v shasum >/dev/null 2>&1; then
  ACTUAL="$(shasum -a 256 "$TMP_DIR/$ASSET" | awk '{ print $1 }')"
else
  echo "verso: neither sha256sum nor shasum found; refusing unverified install" >&2
  exit 1
fi

if [ "$ACTUAL" != "$EXPECTED" ]; then
  echo "verso: SHA-256 mismatch for $ASSET!" >&2
  echo "  expected: $EXPECTED" >&2
  echo "  actual:   $ACTUAL" >&2
  exit 1
fi
echo "SHA-256 verified: $ACTUAL"

mkdir -p "$INSTALL_DIR"
chmod +x "$TMP_DIR/$ASSET"
mv "$TMP_DIR/$ASSET" "$INSTALL_DIR/verso"

echo "Installed verso to $INSTALL_DIR/verso"
"$INSTALL_DIR/verso" selftest || true

case ":$PATH:" in
  *":$INSTALL_DIR:"*) ;;
  *)
    echo ""
    echo "Add $INSTALL_DIR to your PATH:"
    echo "  export PATH=\"$INSTALL_DIR:\$PATH\""
    ;;
esac
