import sys, json, itertools, subprocess, math
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, r'L:\Erdos 142\01_Canonical_Repos\external-references\wu-4a-2026\versions\v4')
import search_flags as sf

ENG = Path(r'L:\Erdos 142\04_Research_Campaigns\11_Dec14_OmniFrontier_Breakthroughs\05_CapSet_4a_WorldRecord_Lean4\engine')
EXE = ENG / 'flag_search.exe'

def run_config(m, rs, secs=25.0, seed=777):
    w = sum(rs)
    profiles, wt = sf.weight(m, rs)
    E_list = list(wt.keys())
    wt_list = [wt[e] for e in E_list]
    E = {e: k for k, e in enumerate(E_list)}

    # Strictly Gu-compatible constraints (all blocks width <= 2!):
    assert all(r in (1, 2) for r in rs), "Block widths must be in {1, 2} for verbatim Gu Section 3.3-3.4!"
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
    g = 0
    for v in wt_list: g = math.gcd(g, v)
    w_scaled = [v // g for v in wt_list]
    # If weights exceed int64, shift right slightly for search (exact verification still uses exact ints!)
    shift = 0
    mx = max(w_scaled)
    while mx >= (1 << 54):
        mx >>= 1
        shift += 1
    w_search = [max(1, v >> shift) if v > 0 else 0 for v in w_scaled]
    scale = float(factor * F(g << shift, den))

    tag = f"m{m}_{''.join(map(str, rs))}"
    inst_path = ENG / f"inst_{tag}.txt"
    out_path = ENG / f"sol_{tag}.txt"
    with inst_path.open('w') as f:
        f.write(f"{N} {len(bad)} {scale:.18e}\n")
        for v in w_search: f.write(f"{v}\n")
        for cl in bad:
            f.write(f"{len(cl)} " + " ".join(map(str, cl)) + "\n")

    print(f"\n=== PHASE 2 SEARCH: m={m} rs={rs} (w={w}, N={N}, cons={len(bad)}, shift={shift}, secs={secs}) ===", flush=True)
    subprocess.run([str(EXE), str(inst_path), str(out_path), str(secs), str(seed)], check=True)
    lines = out_path.read_text().strip().splitlines()
    sel = [int(x) for x in lines[1:]]
    sel_set = set(sel)
    for cl in bad:
        assert not all(j in sel_set for j in cl), f"CONSTRAINT VIOLATED: {cl}"
    exact_mass = sum(wt_list[i] for i in sel)
    exact_eta = factor * F(exact_mass, den)
    wu_eta = F(10661655, 33554432)
    beat = " <=== NEW WORLD RECORD ETA!!" if exact_eta > wu_eta else ""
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
    # 1. m=3 all-width-2 and 9-row windows!
    run_config(3, (2,2,2,2), secs=25.0, seed=1111)
    run_config(3, (2,2,2,2,1), secs=25.0, seed=2222)
    # 2. m=4 (prefix 31/32 = 0.96875!!) 9-row windows!
    run_config(4, (2,2,2,1,1,1), secs=25.0, seed=3333)
    run_config(4, (2,2,2,2,1), secs=30.0, seed=4444)
    run_config(4, (2,2,2,1,2), secs=25.0, seed=5555)
    # 3. Also test m=3 (2,2,1,2,1) and (2,2,2,1,1) longer!
    run_config(3, (2,2,2,1,1,1), secs=25.0, seed=6666)
