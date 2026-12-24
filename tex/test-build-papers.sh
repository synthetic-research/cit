#!/usr/bin/env bash
# Exercise control flow without making assumptions about TeX's output or speed.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/repo/tex" "$tmp/bin"
cp "$here/build-papers.sh" "$tmp/repo/tex/"
for paper in structure structure-record algebra logic resources maximality-supplement summed-counts-supplement sources-note; do
    mkdir -p "$tmp/repo/tex/$paper"
    touch "$tmp/repo/tex/$paper/main.tex"
done

cat > "$tmp/bin/lualatex" <<'STUB'
#!/usr/bin/env bash
set -eu
if [[ "${1:-}" == --version ]]; then echo stub; exit 0; fi
if [[ "${TEST_FAIL:-}" == "${PWD##*/}" ]]; then exit 1; fi
visits=$(cat visits 2>/dev/null || echo 0)
visits=$((visits+1))
echo "$visits" > visits
if [[ "${TEST_UNDEFINED:-}" == "${PWD##*/}" ]]; then
    echo 'LaTeX Warning: There were undefined references.' > main.log
elif [[ "${TEST_RERUN:-}" == "${PWD##*/}" && "$visits" -lt 4 ]]; then
    echo 'LaTeX Warning: Label(s) may have changed. Rerun to get cross-references right.' > main.log
else
    echo OK > main.log
fi
printf 'stub PDF, pass %s' "$visits" > main.pdf
STUB
cat > "$tmp/bin/bibtex" <<'STUB'
#!/usr/bin/env bash
set -eu
if [[ "${1:-}" == --version ]]; then echo stub; exit 0; fi
echo OK > main.blg
STUB
chmod +x "$tmp/bin/"*
export PATH="$tmp/bin:$PATH"
build="$tmp/repo/tex/build-papers.sh"
out="$tmp/out"

# Normally the initial pass and two post-BibTeX passes suffice.
bash "$build" "$out" >/dev/null
test "$(find "$out/pdf" -name '*.pdf' | wc -l)" -eq 8
test "$(wc -l < "$out/pdf/SHA256SUMS")" -eq 8

# A document with moving references gets additional passes.
TEST_RERUN=resources bash "$build" "$out" >/dev/null
grep -q 'pass 4' "$out/pdf/resources.pdf"

# A failed compiler or nonconvergent references makes the bundle fail, without
# allowing a successful PDF/checksum from an earlier build to be mistaken for it.
if TEST_FAIL=logic bash "$build" "$out" >/dev/null 2>&1; then
    echo 'Unexpected successful compiler failure' >&2
    exit 1
fi
test ! -f "$out/pdf/logic.pdf"
test ! -f "$out/pdf/SHA256SUMS"

if TEST_UNDEFINED=algebra bash "$build" "$out" >/dev/null 2>&1; then
    echo 'Unexpected successful unresolved references' >&2
    exit 1
fi
test ! -f "$out/pdf/algebra.pdf"
test ! -f "$out/pdf/SHA256SUMS"
echo 'Manuscript build control-flow tests passed.'
