#!/usr/bin/env python3
r"""
Adversarial Negative Tamper Test Suite for Pillar 5 (CapSet4aRecord).
Verifies that EVERY typed mutation across all 5 certificate components is cleanly REJECTED:
  T8-T13: corrupt each of the four score vectors and two head vectors in turn.
  T1: Mutated FlagTable edge (breaks valid extension / mass)
  T2: Distance-2 PivotCode codeword mutation (breaks Hamming distance >= 4)
  T3: Corrupted 7D Alphabet U (breaks F_3^7 \ (-T - T))
  T4: Inflated Round 3 rate witness sInt (breaks two-step recursion inequality)
  T5: Inflated Round 3 price X_int (breaks X < N * p)
  T6: Inflated 1D target 2.2297148817 (+1e-10 above certified 2.2297148816 -> breaks Perron criterion)
  T7: Inflated 2D target 2.2297149009 (+1e-10 above certified 2.2297149008 -> breaks 2D Perron criterion)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
"""
import copy, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_oracle as vo


def expect_fail(name, fn):
    try:
        fn()
    except AssertionError as exc:
        print(f"  [TAMPER REJECTED OK] {name}: {exc}")
        return True
    print(f"  [FAIL — TAMPER ACCEPTED!!] {name}")
    return False


def main():
    print("=== ADVERSARIAL NEGATIVE TAMPER TEST SUITE (PILLAR 5) ===")
    edges, _, _ = vo.verify_flag_table()
    code, _, _ = vo.verify_pivot_code()
    rounds = vo.verify_bootstrap_and_2d(target_2d=None)

    results = []

    # T1: Mutate one flag-table edge
    bad_edges = list(edges)
    bad_edges[0] = (0, 1249)
    results.append(expect_fail("T1_FlagTable_BadEdge", lambda: vo.verify_flag_table(bad_edges)))

    # T2: Replace codeword 1 with a distance-2 neighbor of codeword 0 (1023 = 0b1111111111 -> flip bit 9 off, bit 10 on = 1535)
    bad_code = list(code)
    bad_code[1] = (bad_code[0] ^ (1 << 9)) | (1 << 10)
    results.append(expect_fail("T2_PivotCode_Dist2Violation", lambda: vo.verify_pivot_code(bad_code)))

    # T3: Corrupt 7D alphabet U by replacing first element with 0 (which lies in -T-T)
    txt = (vo.ROOT / "CapSet4aRecord" / "Alphabets7D.lean").read_text(encoding="utf-8")
    import re
    listU = [int(x) for x in re.findall(r"\d+", re.search(r"def listU : List Nat := \[(.*?)\]", txt, re.S).group(1))]
    bad_U = [0] + listU[1:]
    results.append(expect_fail("T3_Alphabets7D_CorruptedU", lambda: vo.verify_alphabets_7d(bad_U)))

    # T4: Inflate Round 3 rate witness sInt by +1e9
    r_bad_s = copy.deepcopy(rounds)
    r_bad_s[3]["sInt"] += 10**9
    results.append(expect_fail("T4_Bootstrap_InflatedRateS", lambda: vo.verify_bootstrap_and_2d(r_bad_s, target_2d=None)))

    # T5: Inflate Round 3 price xInt by +1000
    r_bad_x = copy.deepcopy(rounds)
    r_bad_x[3]["xInt"] += 1000
    results.append(expect_fail("T5_Bootstrap_InflatedPriceX", lambda: vo.verify_bootstrap_and_2d(r_bad_x, target_2d=None)))

    # T6: Inflate Round 3 1D target from 22297148816 to 22297148817 (+1e-10)
    r_bad_t1 = copy.deepcopy(rounds)
    r_bad_t1[3]["targetInt"] = 22297148817
    results.append(expect_fail("T6_Bootstrap_Inflated1DTarget_22297148817", lambda: vo.verify_bootstrap_and_2d(r_bad_t1, target_2d=None)))

    # T7: Inflate 2D target from 22297149008 to 22297149009 (+1e-10)
    results.append(expect_fail("T7_Bootstrap_Inflated2DTarget_22297149009", lambda: vo.verify_bootstrap_and_2d(copy.deepcopy(rounds), target_2d=22297149009)))

    vo.verify_walk_sync()
    for index, key in enumerate(("ff", "gf", "fr", "gr", "h0", "h1"), start=8):
        bad = (-1,) * 6 if key.startswith("h") else (1,) * 6
        results.append(expect_fail(f"T{index}_Walk_{key}",
                                   lambda: vo.verify_walk_sync(**{key: bad})))

    passed = sum(results)
    print(f"=== TAMPER SUITE RESULT: {passed}/{len(results)} TAMPERS REJECTED ===")
    sys.exit(0 if passed == len(results) else 1)


if __name__ == "__main__":
    main()
