# Claims & Verification Boundaries (Pillar 5 — Cap Set Constant `4a`)

## Machine-Checked Lean 4.35.0 Claims (`CapSet4aRecord`, 30 Audited Theorems)

| Claim ID | Lean Theorem | Verified Property | Axiom Footprint |
|---|---|---|---|
| C5.1 | `FlagTable.flag_table_basic_and_mass`, `flag_table_triangles_and_bidir`, `flag_table_eta_identity`, `flag_table_beats_wu_v4` | 9-row, 401-edge flag table (`m=3`, `rs=(2,2,2,2,1)`): out-deg $\le 2$, in-deg $\le 2$ in single block, no directed 3-cycles, same-block bidirectionality across all 1,250 profiles, exact mass $23{,}335{,}297{,}024 / 2^{36}$, $\eta = 42{,}728{,}205 / 134{,}217{,}728 > 10{,}661{,}655 / 33{,}554{,}432$ | `[]` (ZERO axioms!) |
| C5.2 | `PivotCode.pivot_code_valid_and_area`, `pivot_code_B_bound_ge_120`, `pivot_code_beats_wu_v3` | 132 codewords of weight 10 in `{0..19}`, pairwise Hamming distance $\ge 4$, shift $\le 18$, exact area $146{,}151 / 131{,}072 > 72{,}785 / 65{,}536$, exact binomial-tail bound $B = 5{,}031{,}427 / 15{,}625{,}000 = 0.322011328 > 0.320731$ for all $b \ge 120$ | `[propext]` / `[]` |
| C5.3 | `Alphabets7D.alphabets_7d_certified` | Lu's 7D alphabets `T` (`160`), `U = F_3^7 \ (-T-T)` (`200`), `M` (`182`) with `(-M-M) ∩ U = ∅` and full hierarchical 3-coloring structure of Gu Section 5 | `[propext]` |
| C5.4 | `WalkSync.atoms27_sync_and_scores_verified`, `closed_walk_synchronization`, `perron_det_criterion` | 27-atom walk (`L_1=13, L_2=14, D=964, n_7=134`) checked over all $27^3 = 19{,}683$ triples (both orientations) + algebraic synchronization & 2×2 Perron criterion | `[propext]` / `[propext, Classical.choice, Quot.sound]` |
| C5.5 | `BootstrapCert.divDown_sound`, `divUp_sound`, `mulDown_sound`, `mulUp_sound`, `powUpFuel_sound`, `powDownFuel_sound`, `kronecker_slot_extract`, `kronecker_shifts_faithful`, `bootstrap_chain_links`, `bootstrap_round0..3_verified`, `beats_gu_and_wu_v4`, `master_capset_4a_world_record_certificate` | Soundness of outward-rounded `Nat` arithmetic & Kronecker slot extraction; exact 4-round rational bootstrap chain `2 -> 2.2293935628 -> 2.2297144199 -> 2.2297148809 -> 2.2297148816` with certified zero-carry Kronecker DP; strictly beats Gu (`2.229710563`) and Wu v4 (`2.22969266`) | `[propext]` (master theorem & all 4 Palomar targets choice-free!) |

## Exact-Integer Python Oracle Claims (`scripts/verify_oracle.py`, Stdlib Only, Zero Floats)
- **C5.6 (1D Replay):** Independently re-verifies C5.1–C5.5 directly from the `.lean` source files in 0.53s with zero floats.
- **C5.7 (Exact 2D Score DP):** Certifies the exact joint 2D bad-walk elimination on Round 3 `(X, O)` via exact integer arithmetic (zero floats), yielding **$C_4 > 2.2297149008$**.
- **C5.8 (Adversarial Tamper Resistance):** `scripts/tamper_test.py` confirms 7/7 typed mutations (including `+1e-10` perturbations to `2.2297148817` and `2.2297149009`) are rejected.

## Explicit Non-Claims & Imported Analytic Architecture
- **Asymptotic / Continuous Bridge:** This zero-Mathlib Lean 4.35.0 repository formally certifies **all finite combinatorial objects, algebraic synchronization lemmas, outward-rounded arithmetic soundness, and the 4-round exact numerical bootstrap certificate** required to instantiate the recursive cap-set theorem of Lu (`arXiv:2611.30110`), Wu (`deletfsi`), and Alex Gu (`gu-4a-2026`, Sections 2–6). The asymptotic limit passage (converting the Perron eigenvalue $> 1$ and the finite two-step rate inequalities into $\liminf_{n \to \infty} r_3(\mathbb{F}_3^n)^{1/n} \ge 2.2297148816$) is cited from Gu (`gu-4a-2026`, Sections 2–6) and is NOT re-formalized from real-analysis primitives in this zero-Mathlib package.
- **Erdős Problem #142:** Erdős Problem #142 remains OPEN; cap-set lower bounds in $\mathbb{F}_3^n$ address the finite-field benchmark constant `4a`, not the integer asymptotic $r_3(N)$ conjecture.
