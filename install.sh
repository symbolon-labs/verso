#!/bin/sh
# Verified one-command installer for verso (Symbolon Labs)
# Usage: curl -fsSL https://symbolonlabs.com/verso/install.sh | sh
# Options:
#   VERSO_VERSION=v0.9.0            Release tag (default: v0.9.0)
#   VERSO_INSTALL_DIR=~/.local/bin  Destination directory

set -eu

REPO="symbolon-labs/verso"
DEFAULT_VERSION="v0.9.0"
VERSION="${VERSO_VERSION:-$DEFAULT_VERSION}"
INSTALL_DIR="${VERSO_INSTALL_DIR:-$HOME/.local/bin}"
OFF_ORIGIN_BASE="https://symbolonlabs.com/verso"

OS="$(uname -s)"
ARCH="$(uname -m)"

ASSET=""
PINNED_SHA256=""
case "$OS/$ARCH" in
  Darwin/arm64|Darwin/aarch64)
    ASSET="verso-aarch64-apple-darwin"
    PINNED_SHA256="17d50521b3984fbb928023d04a58412f83c507c1df5d320d8e890f3a4f4f68a3"
    ;;
  Linux/x86_64|Linux/amd64)
    ASSET="verso-x86_64-unknown-linux-musl"
    PINNED_SHA256="115f7dcecd18fa7b73665e2d3abb8e3abb2f258d01344139852fd050edad309e"
    ;;
  Linux/aarch64|Linux/arm64)
    ASSET="verso-aarch64-unknown-linux-musl"
    PINNED_SHA256="1cec043061180580b695284c0a746718d2d9d6bb963b5fc7579f64be6f696ac8"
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
  echo "verso: checksum entry for $ASSET missing in GitHub checksums.txt" >&2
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
  echo "verso: SHA-256 mismatch against GitHub checksums.txt for $ASSET!" >&2
  echo "  expected: $EXPECTED" >&2
  echo "  actual:   $ACTUAL" >&2
  exit 1
fi

if [ "$VERSION" = "$DEFAULT_VERSION" ]; then
  if [ "$ACTUAL" != "$PINNED_SHA256" ]; then
    echo "verso: SHA-256 mismatch against pinned $DEFAULT_VERSION digest for $ASSET!" >&2
    echo "  pinned: $PINNED_SHA256" >&2
    echo "  actual: $ACTUAL" >&2
    exit 1
  fi
  curl -fsSL "$OFF_ORIGIN_BASE/checksums-$VERSION.txt" -o "$TMP_DIR/off-origin-checksums.txt"
  OFF_ORIGIN="$(awk -v f="$ASSET" '$2 == f { print $1 }' "$TMP_DIR/off-origin-checksums.txt")"
  if [ -z "$OFF_ORIGIN" ] || [ "$ACTUAL" != "$OFF_ORIGIN" ]; then
    echo "verso: SHA-256 mismatch against off-origin symbolonlabs.com checksums for $ASSET!" >&2
    echo "  off-origin: ${OFF_ORIGIN:-<missing>}" >&2
    echo "  actual:     $ACTUAL" >&2
    exit 1
  fi
  echo "SHA-256 verified (GitHub + symbolonlabs.com off-origin pin): $ACTUAL"
else
  echo "SHA-256 verified (GitHub release checksums.txt): $ACTUAL"
fi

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
