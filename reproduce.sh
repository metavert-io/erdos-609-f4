#!/usr/bin/env bash
# reproduce.sh: rebuild and check the Lean proof of f(4) = 7 (Erdős Problem #609, the case n = 4).
#
#   ./reproduce.sh                 the segmented proof (default): about 8.5-11 min, 11.4-12.6 GB peak memory
#   ./reproduce.sh --single        each certificate in one declaration: about 8-11 min, 14-18 GB peak memory
#   ./reproduce.sh --leanchecker   also replay the compiled module through the kernel (5-7 min, 8.7 GB)
#
# Needs elan (which installs the pinned Lean 4.33.1), git and curl, about 13 GB of free memory (about 19 GB
# with --single) and about 8 GB of disk. Times are for one 2026 Apple-silicon desktop, without downloads.
# Steps: (1) SHA-256 of the sources and build files against SHA256SUMS; (2) the dependencies pinned in
# lake-manifest.json and Mathlib's build cache; (3) the definitions copied from formal-conjectures, compared
# byte for byte with the pinned upstream file; (4) lake build; (5) the statement and its axioms, which must be
# exactly propext, Classical.choice and Quot.sound; (6) optionally leanchecker; (7) SHA-256 again.
# Ends with REPRODUCTION OK; any failure exits non-zero.
set -euo pipefail
cd "$(dirname "$0")"

variant=seg
run_checker=0
for arg in "$@"; do
  case "$arg" in
    --single) variant=single ;;
    --leanchecker) run_checker=1 ;;
    -h|--help) sed -n '2,14p' "$0"; exit 0 ;;
    *) echo "unknown option: $arg (see --help)" >&2; exit 2 ;;
  esac
done
if [ "$variant" = seg ]; then
  lib=Erdos609F4Seg; mod=Erdos609_f4_eq_seven_seg
else
  lib=Erdos609F4Single; mod=Erdos609_f4_eq_seven
fi
src="proof/$mod.lean"
fc_rev=9097e2f90e66d2f6244209cb1c07f7120d17ec53
fc_dir=.lake/packages/formal_conjectures

step() { printf '\n== %s\n' "$*"; }
fail() { printf '\nREPRODUCTION FAILED: %s\n' "$*" >&2; exit 1; }

for tool in lake git curl awk; do
  command -v "$tool" >/dev/null 2>&1 || fail "$tool not found (install elan from https://github.com/leanprover/elan for lake)"
done
if command -v sha256sum >/dev/null 2>&1; then sha=(sha256sum); else sha=(shasum -a 256); fi

step "1/7 SHA-256 of the sources and build files (SHA256SUMS)"
"${sha[@]}" -c SHA256SUMS || fail "a source or build file differs from SHA256SUMS"

step "2/7 dependencies pinned in lake-manifest.json, and Mathlib's build cache"
nice -n 10 lake exe cache get || fail "could not fetch the dependencies or Mathlib's build cache"
got=$(git -C "$fc_dir" rev-parse HEAD) || fail "formal-conjectures was not fetched"
[ "$got" = "$fc_rev" ] || fail "formal-conjectures is at $got, expected $fc_rev"
echo "formal-conjectures at $got"

step "3/7 the copied definitions against formal-conjectures (byte for byte)"
# The block runs from the docstring of monochromaticGraph to the end of the definition of f.
defs() {
  awk 'prev == "/--" && /^The monochromatic subgraph of color `i`/ { n++; p = 1; print prev }
       p { print }
       p && /MonochromaticHasOddCycleLe n m c}$/ { p = 0 }
       { prev = $0 }
       END { if (n != 1) exit 1 }' "$1"
}
upstream=$(defs "$fc_dir/FormalConjectures/ErdosProblems/609.lean") || fail "definition block not found once upstream"
ours=$(defs "$src") || fail "definition block not found exactly once in $src"
[ "$(printf '%s\n' "$ours" | grep -c '^\(noncomputable \)\{0,1\}def ')" = 3 ] || fail "expected three definitions"
[ "$ours" = "$upstream" ] || fail "the definitions in $src differ from formal-conjectures $fc_rev"
echo "identical: monochromaticGraph, MonochromaticHasOddCycleLe, f ($(printf '%s\n' "$ours" | wc -l | tr -d ' ') lines)"

step "4/7 lake build $lib ($src)"
start=$SECONDS
nice -n 10 lake build "$lib" || fail "lake build $lib"
echo "built in $((SECONDS - start)) s"

step "5/7 the statement and its axioms"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Check.lean" <<EOF
import $mod
set_option pp.fullNames true
#check @Erdos609.f_four_eq_seven
#print axioms Erdos609.f_four_eq_seven
EOF
out=$(nice -n 10 lake env lean "$tmp/Check.lean" 2>&1) || { printf '%s\n' "$out"; fail "the check file did not compile"; }
printf '%s\n' "$out"
printf '%s\n' "$out" | grep -qx 'Erdos609.f_four_eq_seven : Erdos609.f 4 = 7' || fail "unexpected statement"
axioms=$(printf '%s\n' "$out" | sed -n "s/^'Erdos609.f_four_eq_seven' depends on axioms: \[\(.*\)\]\$/\1/p")
[ -n "$axioms" ] || fail "no axiom list printed"
sorted=$(printf '%s\n' "$axioms" | tr ',' '\n' | tr -d ' ' | LC_ALL=C sort | tr '\n' ' ')
[ "$sorted" = "Classical.choice Quot.sound propext " ] || fail "unexpected axioms: $axioms"

if [ "$run_checker" = 1 ]; then
  step "6/7 leanchecker $mod (replays every declaration of the module through the kernel)"
  start=$SECONDS
  nice -n 10 lake env leanchecker "$mod" || fail "leanchecker $mod"
  echo "leanchecker passed in $((SECONDS - start)) s"
else
  step "6/7 leanchecker skipped (run with --leanchecker)"
fi

step "7/7 SHA-256 again (nothing changed during the build)"
"${sha[@]}" -c SHA256SUMS || fail "a source or build file changed during the run"

printf '\nREPRODUCTION OK: Erdos609.f_four_eq_seven : Erdos609.f 4 = 7 (%s), axioms propext, Classical.choice, Quot.sound\n' "$src"
