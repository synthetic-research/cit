#!/usr/bin/env bash
# Build each self-contained manuscript from a clean temporary copy.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
out=${1:-"$root/tex/build"}
mkdir -p -- "$out/pdf" "$out/logs"
out=$(cd -- "$out" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

papers=(structure structure-record algebra logic resources maximality-supplement summed-counts-supplement sources-note)
for command in lualatex bibtex; do
    command -v "$command" >/dev/null || {
        echo "Missing required command: $command" >&2
        exit 1
    }
done
if command -v sha256sum >/dev/null; then
    checksum=(sha256sum)
elif command -v shasum >/dev/null; then
    checksum=(shasum -a 256)
else
    echo "Missing SHA-256 tool (sha256sum or shasum)" >&2
    exit 1
fi

# A successful artifact must not contain a PDF left over from an earlier run.
for paper in "${papers[@]}"; do
    rm -f -- "$out/pdf/$paper.pdf"
done
rm -f -- "$out/pdf/SHA256SUMS" "$out/pdf/BUILD.txt"

build_one() (
    paper=$1
    cd -- "$scratch/$paper" || exit 1
    tex=(lualatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error)
    "${tex[@]}" main.tex || exit 1
    bibtex main || exit 1
    # Long manuscripts can shift page numbers after the table of contents
    # changes. Give cross-references time to converge, but keep a hard bound.
    unresolved='undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Label\(s\) may have changed|Rerun to get cross-references right|Rerun to get outlines right'
    for pass in {1..8}; do
        "${tex[@]}" main.tex || exit 1
        test -s main.log || exit 1
        if (( pass >= 2 )) && ! grep -Eiq "$unresolved" main.log; then
            test -s main.pdf || exit 1
            exit 0
        fi
    done
    grep -Ei "$unresolved" main.log || true
    echo "References or citations did not converge in $paper after 8 post-BibTeX passes" >&2
    exit 1
)

status=0
for paper in "${papers[@]}"; do
    echo "Building $paper"
    mkdir -p -- "$scratch/$paper"
    cp -R -- "$root/tex/$paper/." "$scratch/$paper/"
    if build_one "$paper" >"$out/logs/$paper.txt" 2>&1; then
        cp -- "$scratch/$paper/main.pdf" "$out/pdf/$paper.pdf"
    else
        echo "Build failed: $paper (see $out/logs/$paper.txt)" >&2
        tail -n 50 "$out/logs/$paper.txt" >&2
        status=1
    fi
    if [[ -f "$scratch/$paper/main.log" ]]; then
        cp -- "$scratch/$paper/main.log" "$out/logs/$paper.log"
    fi
    if [[ -f "$scratch/$paper/main.blg" ]]; then
        cp -- "$scratch/$paper/main.blg" "$out/logs/$paper.blg"
    fi
done
if (( status != 0 )); then
    exit "$status"
fi

{
    printf 'Source commit: '
    git -C "$root" rev-parse HEAD 2>/dev/null || printf 'unknown (source archive)\n'
    printf 'Working-tree status (empty means clean):\n'
    git -C "$root" status --porcelain 2>/dev/null || true
    lualatex --version
    bibtex --version
} >"$out/pdf/BUILD.txt"
(
    cd -- "$out/pdf"
    for paper in "${papers[@]}"; do
        "${checksum[@]}" "$paper.pdf"
    done > SHA256SUMS
)
echo "PDFs and build record: $out/pdf"
