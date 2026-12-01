#!/usr/bin/env bash
# Rerunnable verification for lean-A076495. Writes VERIFICATION.log.
set -u
cd "$(dirname "$0")"
export PATH=$HOME/.elan/bin:$PATH
L=VERIFICATION.log
{
echo "== lean-A076495 verification  $(date '+%Y-%m-%d %H:%M:%S %Z')"
echo "toolchain: $(cat lean-toolchain)"; echo "mathlib rev: $(grep -m1 '"rev"' lake-manifest.json | tr -d ' ,')"
echo "== source scan (sorry|admit|axiom|native_decide|set_option|implemented_by|extern):"
rg -n -w 'sorry|admit|axiom|native_decide|set_option|implemented_by|extern|opaque' A076495.lean A076495/ || echo "  none"
echo "== memory before build"; free -h | sed -n 1,2p
echo "== lake build"; lake build 2>&1 | tail -3; echo "RC_build=${PIPESTATUS[0]}"
echo "== #print axioms (Axioms.lean)"; lake env lean Axioms.lean > /tmp/ax.$$ 2>&1; echo "RC_axioms=$?"
cat /tmp/ax.$$
echo "-- count: $(grep -c 'depends on axioms' /tmp/ax.$$) theorems report axioms; non-standard lines:"
grep 'depends on axioms' /tmp/ax.$$ | grep -v -E "\[((propext|Classical.choice|Quot.sound)(, )?)+\]$" || echo "  none"
grep -c 'does not depend on any axioms' /tmp/ax.$$ | sed 's/^/-- axiom-free theorems: /'
echo "== negative control 1 (must show sorryAx)"; lake env lean negctl/NegControl.lean 2>&1 | grep -E "sorry"
echo "== negative control 2 (wrong OEIS value a(3)=9; must FAIL)"; lake env lean negctl/NegTest.lean > /tmp/neg.$$ 2>&1; echo "RC_neg2=$? (nonzero expected)"; head -c 400 /tmp/neg.$$; echo
echo "== negative control 3 (17-prime product <= 15/4, false; must FAIL)"; lake env lean negctl/NegTest2.lean > /tmp/neg3.$$ 2>&1; echo "RC_neg3=$? (nonzero expected)"; head -c 300 /tmp/neg3.$$; echo; rm -f /tmp/neg3.$$
echo "== independent check of test values: Python brute force vs b-file vs Summary.lean"
python3 - <<'PY'
import re
def sig(x): return sum(d for d in range(1,x+1) if x%d==0)
first={}
for x in range(1,2000):
    r=sig(x)%x
    first.setdefault(r,x)
b=dict(tuple(map(int,l.split())) for l in open('data/b076495.txt') if l.strip() and not l.startswith('#'))
src=open('A076495/Summary.lean').read()
lean={int(n):int(v) for n,v in re.findall(r'theorem a_(\d+) : a \d+ = (\d+)',src)}
bad=[n for n in lean if not (lean[n]==b[n]==first.get(n))]
print(f"lean tests={len(lean)} n={sorted(lean)}; mismatches={bad}")
from fractions import Fraction as F
from math import prod
P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257]
g=lambda L: prod((F(q,q-1) for q in L), start=F(1))
N5=[q for q in P if q!=5]
print("5∤x: prod first15", float(g(N5[:15])), "<3:", g(N5[:15])<3, "; first16", float(g(N5[:16])), "; bound", prod(N5[:16]))
print("k>=5: prod first53", float(g(P[:53])), "<=5:", g(P[:53])<=5, "; first54", float(g(P)), "; bound", prod(P))
print("k=3: prod first7", float(g(P[:7])), "; first8", float(g(P[:8])))
PY
rm -f /tmp/ax.$$ /tmp/neg.$$
echo "== file line counts"; wc -l A076495.lean A076495/*.lean README.md
echo "== sha256"; sha256sum A076495.lean A076495/*.lean Axioms.lean negctl/*.lean verify.sh
} > $L 2>&1
echo done
