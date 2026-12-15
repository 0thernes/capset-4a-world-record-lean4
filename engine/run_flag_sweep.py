import sys, json, itertools, subprocess, time
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, r'L:\Erdos 142\01_Canonical_Repos\external-references\wu-4a-2026\versions\v4')
import search_flags as sf

ENG = Path(r'L:\Erdos 142\04_Research_Campaigns\11_Dec14_OmniFrontier_Breakthroughs\05_CapSet_4a_WorldRecord_Lean4\engine')
EXE = ENG / 'flag_search.exe'

def run_config(m, rs, secs=15.0, seed=42):
    w = sum(rs)
    profiles, wt = sf.weight(m, rs)
    E_list = list(wt.keys())
    wt_list = [wt[e] for e in E_list]
    E = {e: k for k, e in enumerate(E_list)}

    # Wu v4 constraints + Alex Gu upper-end constraints!
    forbidden = set(sf.constraints(profiles, rs, m, wt))
    inc_by_Q = defaultdict(list)
    for (P, Q), k in E.items():
        blk = [i for i in range(len(rs)) if P[i] != Q[i]][0]
        inc_by_Q[Q].append((blk, k))
    for Q, lst in inc_by_Q.items():
        for (b1, k1), (b2, k2) in itertools.combinations(lst, 2):
            if b1 != b2:
                forbidden.add((min(k1, k2), max(k1, k2)))
        by_blk = defaultdict(list)
        for b, k in lst: by_blk[b].append(k)
        for b, ks in by_blk.items():
            if len(ks) >= 3:
                for trip in itertools.combinations(ks, 3):
                    forbidden.add(tuple(sorted(trip)))

    bad = sorted(forbidden)
    N = len(E_list)
    den = 1 << (w * (m + 1))
    factor = F(2**(m + 1) - 1, 2**(m + 1))
    # Scale weights by GCD so they fit comfortably in int64!
    import math
    g = 0
    for v in wt_list: g = math.gcd(g, v)
    w_scaled = [v // g for v in wt_list]
    assert max(w_scaled) < (1 << 55), f"Weight overflow: {max(w_scaled)}"
    scale = float(factor * F(g, den))

    tag = f"m{m}_{''.join(map(str, rs))}"
    inst_path = ENG / f"inst_{tag}.txt"
    out_path = ENG / f"sol_{tag}.txt"
    with inst_path.open('w') as f:
        f.write(f"{N} {len(bad)} {scale:.18e}\n")
        for v in w_scaled: f.write(f"{v}\n")
        for cl in bad:
            f.write(f"{len(cl)} " + " ".join(map(str, cl)) + "\n")

    print(f"\n=== SEARCHING m={m} rs={rs} (w={w}, N={N}, cons={len(bad)}, secs={secs}) ===", flush=True)
    subprocess.run([str(EXE), str(inst_path), str(out_path), str(secs), str(seed)], check=True)
    lines = out_path.read_text().strip().splitlines()
    sel = [int(x) for x in lines[1:]]
    # Independently verify EVERY constraint in Python!
    sel_set = set(sel)
    for cl in bad:
        assert not all(j in sel_set for j in cl), f"CONSTRAINT VIOLATED: {cl}"
    exact_mass = sum(wt_list[i] for i in sel)
    exact_eta = factor * F(exact_mass, den)
    wu_eta = F(10661655, 33554432)
    beat = " <=== SHATTERS WU v4 & ALEX GU!!" if exact_eta > wu_eta else ""
    print(f"  EXACT VERIFIED m={m} rs={rs}: |E|={len(sel)} eta={exact_eta} = {float(exact_eta):.12f} (diff={float(exact_eta-wu_eta):+.12f}){beat}", flush=True)
    if exact_eta > wu_eta:
        (ENG / f"winner_{tag}.json").write_text(json.dumps({
            "m": m, "rs": list(rs), "w": w, "num_edges": len(sel),
            "mass": exact_mass, "den": den, "prefix_num": 2**(m+1)-1, "prefix_den": 2**(m+1),
            "eta_num": exact_eta.numerator, "eta_den": exact_eta.denominator,
            "eta_float": float(exact_eta),
            "edges": [list(map(list, E_list[i])) for i in sel]
        }, indent=2))
    return exact_eta

if __name__ == '__main__':
    # 1. Sanity check Wu v4 (3, (1,2,2,1,1))
    run_config(3, (1,2,2,1,1), secs=8.0, seed=101)
    # 2. Attack 8-row m=3 and m=4!
    run_config(3, (1,2,2,1,1,1), secs=15.0, seed=202)
    run_config(3, (1,2,2,2,1), secs=15.0, seed=303)
    run_config(3, (2,2,2,1,1), secs=15.0, seed=404)
    run_config(4, (1,2,2,1,1), secs=12.0, seed=505)
    run_config(4, (1,2,2,1,1,1), secs=20.0, seed=606)
    run_config(4, (1,2,2,2,1), secs=20.0, seed=707)
    run_config(4, (2,2,2,1,1), secs=20.0, seed=808)
    run_config(4, (2,2,2,2), secs=20.0, seed=909)
