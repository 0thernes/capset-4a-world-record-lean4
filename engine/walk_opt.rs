// Fast 2D exact score-polytope optimizer for Wu's 27-atom recursive nested walk!
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)

const S: f64 = 2.2297;

// Class (i, j, h) for classes 0..7
const IJH: [(usize, usize, usize); 7] = [
    (0, 0, 0),
    (0, 0, 1),
    (0, 1, 0),
    (1, 0, 1),
    (1, 1, 0),
    (1, 1, 1),
    (0, 1, 1),
];

// Atom masks by class (exact Gu/Wu 27 atoms)
const CLASSES: [&[u32]; 7] = [
    &[18],
    &[46, 78, 198, 170, 226],
    &[156, 116, 180, 120, 216],
    &[39, 135, 75, 139, 99],
    &[29, 85, 57, 177, 209],
    &[109, 173, 205, 229, 233],
    &[236],
];

struct Weights {
    w_mid: [f64; 7],
    w_0: [[f64; 2]; 7],
    w_last: [[f64; 2]; 7],
}

impl Weights {
    fn new(x_raw: f64, o_raw: f64) -> Self {
        let s7 = S.powi(7);
        let x = x_raw / s7;
        let o = o_raw / s7;
        let mut w_mid = [0.0; 7];
        let mut w_0 = [[0.0; 2]; 7];
        let mut w_last = [[0.0; 2]; 7];
        for k in 0..7 {
            for &r in CLASSES[k] {
                let h = 1 - ((r >> 4) & 1) as usize;
                let m_all = (r & 236).count_ones() as i32;
                let fac = x.powi(m_all) * o.powi(5 - m_all);
                w_mid[k] += fac * ((1 + h) as f64) / S;
                w_0[k][h] += fac;
                let m_l = (r & 204).count_ones() as i32;
                let b5 = ((r >> 5) & 1) as usize;
                w_last[k][b5] += x.powi(m_l) * o.powi(4 - m_l) * ((1 + h) as f64) / S;
            }
        }
        Self { w_mid, w_0, w_last }
    }
}

#[inline]
fn valid_a(v: &[i32; 6]) -> bool {
    2 * v[0] + v[4] <= 0 && 2 * v[1] + v[4] <= 0 && 2 * v[1] + v[5] <= 0 && v[1] + v[2] + v[3] <= 0
}
#[inline]
fn valid_b(v: &[i32; 6]) -> bool {
    v[0] + 2 * v[4] <= 0 && v[1] + v[4] + v[5] <= 0 && v[1] + 2 * v[5] <= 0 && v[2] + v[3] + v[5] <= 0
}
#[inline]
fn valid_h0(v: &[i32; 6]) -> bool {
    2 * v[0] + v[4] >= 1 && 2 * v[1] + v[4] >= 1 && 2 * v[1] + v[5] >= 1 && v[1] + v[2] + v[3] >= 1
}
#[inline]
fn valid_h1(v: &[i32; 6]) -> bool {
    v[0] + 2 * v[4] >= 1 && v[1] + v[4] + v[5] >= 1 && v[1] + 2 * v[5] >= 1 && v[2] + v[3] + v[5] >= 1
}

fn eval_tot(w: &Weights, l1: usize, l2: usize) -> [f64; 4] {
    let l = l1 + l2;
    let mut tot = [0.0; 4];
    for st in 0..2 {
        let mut dp = [[0.0f64; 2]; 2]; // [pos][top]
        // step 0
        for k in 0..7 {
            let (i, j, _) = IJH[k];
            if i != st { continue; }
            for al in 0..2 { dp[j][al] += w.w_0[k][al]; }
        }
        for t in 1..(l - 1) {
            let rev = t >= l1;
            let mut ndp = [[0.0f64; 2]; 2];
            for pos in 0..2 {
                for top in 0..2 {
                    let val = dp[pos][top];
                    if val == 0.0 { continue; }
                    for k in 0..7 {
                        let (i, j, _) = IJH[k];
                        let (u, v) = if rev { (1 - j, 1 - i) } else { (i, j) };
                        if u != pos { continue; }
                        ndp[v][top] += val * w.w_mid[k];
                    }
                }
            }
            dp = ndp;
        }
        // step l-1
        let rev = (l - 1) >= l1;
        for pos in 0..2 {
            for top in 0..2 {
                let val = dp[pos][top];
                if val == 0.0 { continue; }
                for k in 0..7 {
                    let (i, j, _) = IJH[k];
                    let (u, v) = if rev { (1 - j, 1 - i) } else { (i, j) };
                    if u != pos || v != st { continue; }
                    for de in 0..2 {
                        tot[2 * top + de] += val * w.w_last[k][de];
                    }
                }
            }
        }
    }
    tot
}

fn eval_walk(
    w: &Weights,
    tot: &[f64; 4],
    l1: usize,
    l2: usize,
    ff: &[i32; 6],
    fr: &[i32; 6],
    gf: &[i32; 6],
    gr: &[i32; 6],
    h0: &[i32; 6],
    h1: &[i32; 6],
) -> f64 {
    let l = l1 + l2;
    let d_dim = (36 * l - 8) as f64;

    // Determine tight score ranges for flat dense array DP!
    let mut min0 = 0i32;
    let mut max0 = 0i32;
    let mut min1 = 0i32;
    let mut max1 = 0i32;
    for t in 0..l {
        let rev = t >= l1;
        let fv = if rev { fr } else { ff };
        let gv = if rev { gr } else { gf };
        let mut lo0 = i32::MAX; let mut hi0 = i32::MIN;
        let mut lo1 = i32::MAX; let mut hi1 = i32::MIN;
        for k in 0..6 {
            let d0 = fv[k] - if t == 0 { h0[k] } else { 0 };
            let d1 = gv[k] - if t == 0 { h1[k] } else { 0 };
            if d0 < lo0 { lo0 = d0; } if d0 > hi0 { hi0 = d0; }
            if d1 < lo1 { lo1 = d1; } if d1 > hi1 { hi1 = d1; }
        }
        min0 += lo0; max0 += hi0;
        min1 += lo1; max1 += hi1;
    }
    let off0 = -min0;
    let off1 = -min1;
    let span0 = (max0 - min0 + 1) as usize;
    let span1 = (max1 - min1 + 1) as usize;
    let sz = 4 * span0 * span1;
    if sz > 8_000_000 { return 0.0; }

    let mut cur = vec![0.0f64; sz];
    let mut nxt = vec![0.0f64; sz];
    let mut fail = [0.0f64; 4];

    for st in 0..2 {
        cur.fill(0.0);
        let mut lo0 = 0i32; let mut hi0 = 0i32;
        let mut lo1 = 0i32; let mut hi1 = 0i32;
        // step 0
        let mut first = true;
        for k in 0..6 {
            let (i, j, _) = IJH[k];
            if i != st { continue; }
            let s0 = ff[k] - h0[k];
            let s1 = gf[k] - h1[k];
            if first { lo0 = s0; hi0 = s0; lo1 = s1; hi1 = s1; first = false; }
            else { lo0 = lo0.min(s0); hi0 = hi0.max(s0); lo1 = lo1.min(s1); hi1 = hi1.max(s1); }
            let i0 = (s0 + off0) as usize;
            let i1 = (s1 + off1) as usize;
            for al in 0..2 {
                if w.w_0[k][al] > 0.0 {
                    cur[((j * 2 + al) * span0 + i0) * span1 + i1] += w.w_0[k][al];
                }
            }
        }
        for t in 1..(l - 1) {
            let rev = t >= l1;
            let fv = if rev { fr } else { ff };
            let gv = if rev { gr } else { gf };
            // compute new bounds
            let mut nlo0 = i32::MAX; let mut nhi0 = i32::MIN;
            let mut nlo1 = i32::MAX; let mut nhi1 = i32::MIN;
            for k in 0..6 {
                nlo0 = nlo0.min(lo0 + fv[k]); nhi0 = nhi0.max(hi0 + fv[k]);
                nlo1 = nlo1.min(lo1 + gv[k]); nhi1 = nhi1.max(hi1 + gv[k]);
            }
            // clear only active slice of nxt
            for pt in 0..4 {
                for s0 in nlo0..=nhi0 {
                    let base = (pt * span0 + (s0 + off0) as usize) * span1;
                    let b1 = (nlo1 + off1) as usize;
                    let e1 = (nhi1 + off1) as usize;
                    for idx in (base + b1)..=(base + e1) { nxt[idx] = 0.0; }
                }
            }
            for pos in 0..2 {
                // transitions from pos
                let mut tr_cnt = 0;
                let mut tr = [(0usize, 0i32, 0i32, 0.0f64); 6];
                for k in 0..6 {
                    let (i, j, _) = IJH[k];
                    let (u, v) = if rev { (1 - j, 1 - i) } else { (i, j) };
                    if u == pos {
                        tr[tr_cnt] = (v, fv[k], gv[k], w.w_mid[k]);
                        tr_cnt += 1;
                    }
                }
                for top in 0..2 {
                    let pt = pos * 2 + top;
                    for s0 in lo0..=hi0 {
                        let base_src = (pt * span0 + (s0 + off0) as usize) * span1;
                        for s1 in lo1..=hi1 {
                            let val = cur[base_src + (s1 + off1) as usize];
                            if val == 0.0 { continue; }
                            for idx in 0..tr_cnt {
                                let (v, d0, d1, wt) = tr[idx];
                                let dst = ((v * 2 + top) * span0 + (s0 + d0 + off0) as usize) * span1 + (s1 + d1 + off1) as usize;
                                nxt[dst] += val * wt;
                            }
                        }
                    }
                }
            }
            std::mem::swap(&mut cur, &mut nxt);
            lo0 = nlo0; hi0 = nhi0; lo1 = nlo1; hi1 = nhi1;
        }
        // step l-1
        let rev = (l - 1) >= l1;
        let fv = if rev { fr } else { ff };
        let gv = if rev { gr } else { gf };
        for pos in 0..2 {
            for k in 0..6 {
                let (i, j, _) = IJH[k];
                let (u, v) = if rev { (1 - j, 1 - i) } else { (i, j) };
                if u != pos || v != st { continue; }
                let d0 = fv[k];
                let d1 = gv[k];
                for top in 0..2 {
                    let pt = pos * 2 + top;
                    let mut sum_fail = 0.0f64;
                    for s0 in lo0..=hi0 {
                        let base_src = (pt * span0 + (s0 + off0) as usize) * span1;
                        if s0 + d0 < 0 {
                            for s1 in lo1..=hi1 {
                                sum_fail += cur[base_src + (s1 + off1) as usize];
                            }
                        } else {
                            let lim1 = (-1 - d1).min(hi1);
                            if lim1 >= lo1 {
                                for s1 in lo1..=lim1 {
                                    sum_fail += cur[base_src + (s1 + off1) as usize];
                                }
                            }
                        }
                    }
                    if sum_fail > 0.0 {
                        for de in 0..2 {
                            fail[2 * top + de] += sum_fail * w.w_last[k][de];
                        }
                    }
                }
            }
        }
    }
    let m = [tot[0] - fail[0], tot[1] - fail[1], tot[2] - fail[2], tot[3] - fail[3]];
    if m[0] <= 0.0 || m[1] <= 0.0 || m[2] <= 0.0 || m[3] <= 0.0 { return 0.0; }
    let rho = 0.5 * (m[0] + m[3] + ((m[0] - m[3]).powi(2) + 4.0 * m[1] * m[2]).sqrt());
    S * rho.powf(1.0 / d_dim)
}

fn main() {
    // Use strong representative prices (from eta=0.31835 + area=1.115044)
    let w = Weights::new(161.6645, 192.7037);

    let wu_ff = [-8, -8, 6, 2, 16, 16];
    let wu_fr = [0, 6, 3, 3, 0, -6];
    let wu_gf = [0, 6, 7, -1, 0, -6];
    let wu_gr = [-8, -8, 4, 4, 16, 16];
    let wu_h0 = [2, 2, -4, 3, -3, -3];
    let wu_h1 = [13, 8, 1, 1, -6, -1];

    let t14 = eval_tot(&w, 14, 14);
    let t13 = eval_tot(&w, 13, 14);
    println!("Baseline L=(14,14): {:.12}", eval_walk(&w, &t14, 14, 14, &wu_ff, &wu_fr, &wu_gf, &wu_gr, &wu_h0, &wu_h1));
    println!("Baseline L=(13,14): {:.12}", eval_walk(&w, &t13, 13, 14, &wu_ff, &wu_fr, &wu_gf, &wu_gr, &wu_h0, &wu_h1));

    let mut best = 0.0f64;
    let mut best_cfg = String::new();

    // 1. Optimize (L1, L2) AND (a_s, b_s, c_b, dA, dB) + coordinate ascent on HEAD!
    for &(l1, l2) in &[(12, 13), (12, 14), (13, 13), (13, 14), (14, 13), (14, 14), (13, 15), (14, 15), (11, 13), (11, 14)] {
        let tot = eval_tot(&w, l1, l2);
        // Baseline Wu
        let v0 = eval_walk(&w, &tot, l1, l2, &wu_ff, &wu_fr, &wu_gf, &wu_gr, &wu_h0, &wu_h1);
        if v0 > best {
            best = v0;
            best_cfg = format!("L=({},{}) WU_SCORES", l1, l2);
            println!("NEW BEST {:.12} :: {}", best, best_cfg);
        }

        // Sweep compact score scales (fast!)
        for &(a_s, b_s) in &[(4, 3), (4, 4), (6, 4), (6, 5), (6, 6), (8, 5), (8, 6), (8, 7), (2, 2), (2, 1), (4, 2)] {
            for &c_b in &[-2, -1, 0, 1, 2] {
                for &d_a in &[-2, 0, 2] {
                    for &d_b in &[0, 2, 4] {
                        let ff = [-a_s, -a_s, a_s / 2 + d_a, a_s - a_s / 2 - d_a, 2 * a_s, 2 * a_s];
                        let fr = [-2 * c_b, (b_s - c_b).min(2 * b_s), b_s / 2, b_s - b_s / 2, c_b, -b_s];
                        let gf = [-2 * c_b, (b_s - c_b).min(2 * b_s), b_s / 2 + d_b, b_s - b_s / 2 - d_b, c_b, -b_s];
                        let gr = [-a_s, -a_s, a_s / 2, a_s - a_s / 2, 2 * a_s, 2 * a_s];
                        if !(valid_a(&ff) && valid_b(&fr) && valid_b(&gf) && valid_a(&gr)) { continue; }
                        // Try several valid (H0, H1)
                        let hs: [([i32; 6], [i32; 6]); 4] = [
                            (wu_h0, wu_h1),
                            ([1, 1, 0, 0, -1, -1], [1, 1, 1, 0, 0, 0]),
                            ([2, 2, -2, 1, -3, -3], [7, 4, 1, 0, -3, 0]),
                            ([1, 1, -3, 3, -1, -1], [13, 8, 1, 1, -6, -1]),
                        ];
                        for (h0, h1) in &hs {
                            if !(valid_h0(h0) && valid_h1(h1)) { continue; }
                            let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, h0, h1);
                            if v > best {
                                best = v;
                                best_cfg = format!("L=({},{}) ff={:?} fr={:?} gf={:?} gr={:?} h0={:?} h1={:?}", l1, l2, ff, fr, gf, gr, h0, h1);
                                println!("NEW BEST {:.12} :: {}", best, best_cfg);
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. Coordinate ascent around Wu scores on L=(13,14), (13,13), (12,13), (14,14) to optimize H0, H1, ff, fr, gf, gr!
    println!("\n--- Coordinate ascent on (L1, L2, ff, fr, gf, gr, H0, H1) ---");
    for &(l1, l2) in &[(13, 14), (13, 13), (12, 13), (12, 14), (14, 14), (13, 15)] {
        let tot = eval_tot(&w, l1, l2);
        let mut ff = wu_ff; let mut fr = wu_fr; let mut gf = wu_gf; let mut gr = wu_gr;
        let mut h0 = wu_h0; let mut h1 = wu_h1;
        let mut cur_v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &h1);
        for _round in 0..6 {
            let mut improved = false;
            // Shift H0, H1 along valid directions
            for idx in 0..6 {
                for &delta in &[-2, -1, 1, 2] {
                    // Single coordinate
                    h0[idx] += delta;
                    if valid_h0(&h0) {
                        let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &h1);
                        if v > cur_v + 1e-13 { cur_v = v; improved = true; } else { h0[idx] -= delta; }
                    } else { h0[idx] -= delta; }

                    h1[idx] += delta;
                    if valid_h1(&h1) {
                        let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &h1);
                        if v > cur_v + 1e-13 { cur_v = v; improved = true; } else { h1[idx] -= delta; }
                    } else { h1[idx] -= delta; }
                }
            }
            // Coupled nullspace moves on H0: (0,1,4,5) -> (+1,+1,-2,-2) and (2,3) -> (+1,-1)
            for &(d0, d1, d2, d3, d4, d5) in &[
                (1, 1, 0, 0, -2, -2), (-1, -1, 0, 0, 2, 2),
                (0, 0, 1, -1, 0, 0), (0, 0, -1, 1, 0, 0),
                (1, 1, -1, 0, -2, -2), (-1, -1, 1, 0, 2, 2),
                (1, 1, 0, -1, -2, -2), (-1, -1, 0, 1, 2, 2),
            ] {
                let nh0 = [h0[0]+d0, h0[1]+d1, h0[2]+d2, h0[3]+d3, h0[4]+d4, h0[5]+d5];
                if valid_h0(&nh0) {
                    let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &nh0, &h1);
                    if v > cur_v + 1e-13 { h0 = nh0; cur_v = v; improved = true; }
                }
            }
            // Coupled nullspace moves on H1: (0,1,4,5) -> (+2,+1,0,0,-1,0) and (2,3) -> (+1,-1) and (1,2,3,5)->(2,1,0,-1)
            for &(d0, d1, d2, d3, d4, d5) in &[
                (2, 1, 0, 0, -1, 0), (-2, -1, 0, 0, 1, 0),
                (0, 0, 1, -1, 0, 0), (0, 0, -1, 1, 0, 0),
                (0, 2, 1, 0, 0, -1), (0, -2, -1, 0, 0, 1),
                (0, 2, 0, 1, 0, -1), (0, -2, 0, -1, 0, 1),
                (2, 2, 1, 0, -1, -1), (-2, -2, -1, 0, 1, 1),
            ] {
                let nh1 = [h1[0]+d0, h1[1]+d1, h1[2]+d2, h1[3]+d3, h1[4]+d4, h1[5]+d5];
                if valid_h1(&nh1) {
                    let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &nh1);
                    if v > cur_v + 1e-13 { h1 = nh1; cur_v = v; improved = true; }
                }
            }
            // Also tweak (x2, x3) split on ff, fr, gf, gr!
            for &delta in &[-2, -1, 1, 2] {
                ff[2] += delta; ff[3] -= delta;
                if valid_a(&ff) {
                    let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &h1);
                    if v > cur_v + 1e-13 { cur_v = v; improved = true; } else { ff[2] -= delta; ff[3] += delta; }
                } else { ff[2] -= delta; ff[3] += delta; }

                gf[2] += delta; gf[3] -= delta;
                if valid_b(&gf) {
                    let v = eval_walk(&w, &tot, l1, l2, &ff, &fr, &gf, &gr, &h0, &h1);
                    if v > cur_v + 1e-13 { cur_v = v; improved = true; } else { gf[2] -= delta; gf[3] += delta; }
                } else { gf[2] -= delta; gf[3] += delta; }
            }
            if !improved { break; }
        }
        println!("  L=({:2},{:2}) refined = {:.12} | ff={:?} fr={:?} gf={:?} gr={:?} H0={:?} H1={:?}",
                 l1, l2, cur_v, ff, fr, gf, gr, h0, h1);
        if cur_v > best {
            best = cur_v;
            best_cfg = format!("L=({},{}) ff={:?} fr={:?} gf={:?} gr={:?} h0={:?} h1={:?}", l1, l2, ff, fr, gf, gr, h0, h1);
        }
    }
    println!("\nOVERALL BEST: {:.12} :: {}", best, best_cfg);
}
