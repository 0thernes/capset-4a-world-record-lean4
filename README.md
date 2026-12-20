# Finite certificates for a recursive cap-set construction (4a)

## Verify the Lean dependencies

The master certificate and three comparator targets use only `propext`. The flag-table target uses no axioms. Three auxiliary results use `Classical.choice` — closed-walk synchronization and the two power-rounding lemmas. The master theorem is a conjunction of finite tests. The passage to an asymptotic bound uses the construction argument in the paper. The two-dimensional calculation is a separate computation.

Run these commands from the repository root with Lean 4.35.0 and Python 3.11 or later.

```sh
lake build CapSet4aRecord PalomarSolution VerifyAxioms
python3 -B scripts/test_dependencies.py
python3 -B scripts/check_dependencies.py
```

The [checker](scripts/check_dependencies.py) requires one exact report for each of 30 declarations in [VerifyAxioms.lean](VerifyAxioms.lean), including the 4 targets in [comparator.json](comparator.json). It fails on a missing or repeated report, a changed dependency set or a failed Lean process. This checks dependencies of these named declarations. Statement comparison and the mathematical interpretation of the hypotheses require separate review.

**Author:** Alexander Stephen Donahue (`0009-0006-8168-9648`)  
**Affiliation:** Independent Researcher, Spokane, Washington, USA  
**License:** Apache-2.0  
**Leaderboard Target:** `teorth/optimizationproblems` Constant `4a` (cap set lower bound $c$ such that $\max |A| \ge c^{n-o(n)}$ for 3-AP-free $A \subset \mathbb{F}_3^n$; Erdős #142 Master Dossier Point 23)

## Numerical comparisons under the cited transfer argument

Building directly on the recursive cap-set architecture of Lu (`arXiv:2611.30110`), LaVerdi, Linge, Qian, Wu (`deletfsi`, v1–v4), and Alex Gu (`gu-4a-2026`), we introduce **three independent combinatorial improvements** for use in the construction from Sections 2–6 of Gu's paper. The table compares numerical values under that transfer assumption. It gives no priority or current ranking claim.

| Submission / Baseline | Constant `4a` Lower Bound | Verification Mode | Delta vs. Alex Gu (`2.229710563`) |
|---|---:|---|---:|
| Wu v4 (`deletfsi`, Dec 2026) | `2.22969266` | Lean 4 | `-1.7903 × 10^-5` |
| Alex Gu (`gu-4a-2026`, Dec 14, 2026) | `2.229710563` | Python + LaTeX | `0` |
| **This Work (1D Union Bound, Lean 4.35.0)** | **`2.2297148816`** | **Lean 4.35.0 finite certificate and exact oracle** | **`+4.3186 × 10^-6`** |
| **This Work (Exact 2D Score DP)** | **`2.2297149008`** | **Exact Integer Python Oracle (Zero Floats, Stdlib Only)** | **`+4.3378 × 10^-6`** |

## Three Independent Combinatorial Improvements

1. **New 9-Row Binary Subspace Flag Table (`CapSet4aRecord/FlagTable.lean`):**
   - Parameters $m = 3$, block partition $rs = (2, 2, 2, 2, 1)$ (all block widths $\le 2$, preserving Alex Gu Sections 2–3 verbatim), `401` directed edges over `1,250` subspace profiles.
   - Exact window mass $23{,}335{,}297{,}024 / 2^{36}$, yielding exact one-zero retention
     $$\eta = \frac{15}{16}\cdot\frac{23{,}335{,}297{,}024}{2^{36}} = \frac{42{,}728{,}205}{134{,}217{,}728} \approx 0.318349935114$$
     (`+0.000607855618` over Wu v4 / Alex Gu's `10661655 / 33554432 ≈ 0.317742079496`).
2. **Fermionic Distance-4 Pivot Code (`CapSet4aRecord/PivotCode.lean`):**
   - Constant-weight $r = 10$, ambient length $r + m = 20$ (`m = 10`), maximum shift $\le 18$, `132` codewords found by HiGHS MILP, pairwise Hamming distance $\ge 4$ across all `8,646` pairs.
   - Exact shift-sum area $146{,}151 / 131{,}072 \approx 1.115043640137$ (`+0.004432678223` over Wu v3 / Alex Gu's `72785 / 65536 ≈ 1.110610961914`).
   - Machine-certified no-zero retention lower bound $B = 5{,}031{,}427 / 15{,}625{,}000 = 0.322011328$ for all $b \ge 120$ (`+0.001280328` over Alex Gu's `0.320731`).
3. **Asymmetric 27-Step Nested Walk with Compact Integer Scores & Kronecker-Packed Exact `Nat` DP (`WalkSync.lean`, `BootstrapCert.lean`):**
   - Walk parameters $L_1 = 13$ forward + $L_2 = 14$ reverse ($D = 964$, $n_7 = 134$) with compact polytope-optimized integer scores `FF = (-4,-4,4,0,8,8)`, `FR = (0,3,1,2,0,-3)`, `H0 = (2,2,-4,3,-3,-3)`, `GF = (0,3,5,-2,0,-3)`, `GR = (-4,-4,2,2,8,8)`, `H1 = (5,3,0,1,-2,0)`, exhaustively checked over all $27^3 = 19{,}683$ ordered atom triples in both orientations.
   - **Kronecker-Packed Exact `Nat` Polynomial DP** (`S_STEP = 2^40`, slot stride `B = 1120` bits with certified zero-carry bound `< 2^{1120}`): packs 1D score polynomials into a single GMP `Nat`, eliminating intermediate rounding and reducing ALL 4 bootstrap rounds (`2 -> 2.2293935628 -> 2.2297144199 -> 2.2297148809 -> 2.2297148816`) in **4.2 seconds** in the reported run inside the pure Lean 4.35.0 kernel (zero `native_decide`, zero `Id.run`, zero Mathlib).

## Reproducibility

```powershell
# 1. Build zero-Mathlib Lean 4.35.0 certificate + axiom audit (30/30 theorems)
lake build CapSet4aRecord PalomarSolution VerifyAxioms
lake env lean VerifyAxioms.lean

# 2. Run standalone zero-dependency exact-integer oracle (1D 2.2297148816 + 2D 2.2297149008)
python -B scripts/verify_oracle.py

# 3. Run 7-case adversarial negative tamper suite (all 7 mutations must be rejected)
python -B scripts/tamper_test.py

# 4. Run the optional tool suite (multiple tools share the Lean kernel)
python -B scripts/verify_six_kernels.py
```

### Reproduction scope

Use the tracked Lean sources for verification. The two `generate_lean_*.py` programs are historical search tools. They require external source versions and can overwrite the project. They are outside the replay procedure. The [revised paper](paper/main.pdf) and [scope notes](LIMITATIONS.md) separate the numerical computations from the transfer assumption.
