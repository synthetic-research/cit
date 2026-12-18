#!/usr/bin/env bash
# Build each self-contained manuscript from a clean temporary copy.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
out=${1:-"$root/tex/build"}
mkdir -p -- "$out/pdf" "$out/logs"
out=$(cd -- "$out" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

papers=(structure algebra logic resources maximality-supplement sources-note)
for command in lualatex bibtex sha256sum; do
    command -v "$command" >/dev/null || {
        echo "Missing required command: $command" >&2
        exit 1
    }
done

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
    "${tex[@]}" main.tex || exit 1
    "${tex[@]}" main.tex || exit 1
    # The last pass must not leave missing references/citations.
    if grep -Ei 'undefined references|undefined citations|Citation .* undefined|Reference .* undefined|Label\(s\) may have changed|Rerun to get cross-references right' main.log; then
        echo "Unresolved references or citations in $paper" >&2
        exit 1
    fi
    test -s main.pdf || exit 1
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
        sha256sum "$paper.pdf"
    done > SHA256SUMS
)
echo "PDFs and build record: $out/pdf"
