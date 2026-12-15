// Fast coordinate-ascent + targeted sweep on Wu's 27-atom walk!
const S: f64 = 2.2297;
const IJH: [(usize, usize, usize); 7] = [(0,0,0),(0,0,1),(0,1,0),(1,0,1),(1,1,0),(1,1,1),(0,1,1)];
const CLASSES: [&[u32]; 7] = [
    &[18], &[46,78,198,170,226], &[156,116,180,120,216],
    &[39,135,75,139,99], &[29,85,57,177,209], &[109,173,205,229,233], &[236],
];
struct Weights { w_mid: [f64; 7], w_0: [[f64; 2]; 7], w_last: [[f64; 2]; 7] }
impl Weights {
    fn new(x_raw: f64, o_raw: f64) -> Self {
        let s7 = S.powi(7);
        let (x, o) = (x_raw / s7, o_raw / s7);
        let (mut w_mid, mut w_0, mut w_last) = ([0.0; 7], [[0.0; 2]; 7], [[0.0; 2]; 7]);
        for k in 0..7 {
            for &r in CLASSES[k] {
                let h = 1 - ((r >> 4) & 1) as usize;
                let m_all = (r & 236).count_ones() as i32;
                let fac = x.powi(m_all) * o.powi(5 - m_all);
                w_mid[k] += fac * ((1 + h) as f64) / S;
                w_0[k][h] += fac;
                let m_l = (r & 204).count_ones() as i32;
                w_last[k][((r >> 5) & 1) as usize] += x.powi(m_l) * o.powi(4 - m_l) * ((1 + h) as f64) / S;
            }
        }
        Self { w_mid, w_0, w_last }
    }
}
#[inline] fn valid_a(v: &[i32; 6]) -> bool { 2*v[0]+v[4]<=0 && 2*v[1]+v[4]<=0 && 2*v[1]+v[5]<=0 && v[1]+v[2]+v[3]<=0 }
#[inline] fn valid_b(v: &[i32; 6]) -> bool { v[0]+2*v[4]<=0 && v[1]+v[4]+v[5]<=0 && v[1]+2*v[5]<=0 && v[2]+v[3]+v[5]<=0 }
#[inline] fn valid_h0(v: &[i32; 6]) -> bool { 2*v[0]+v[4]>=1 && 2*v[1]+v[4]>=1 && 2*v[1]+v[5]>=1 && v[1]+v[2]+v[3]>=1 }
#[inline] fn valid_h1(v: &[i32; 6]) -> bool { v[0]+2*v[4]>=1 && v[1]+v[4]+v[5]>=1 && v[1]+2*v[5]>=1 && v[2]+v[3]+v[5]>=1 }

fn eval_tot(w: &Weights, l1: usize, l2: usize) -> [f64; 4] {
    let l = l1 + l2;
    let mut tot = [0.0; 4];
    for st in 0..2 {
        let mut dp = [[0.0f64; 2]; 2];
        for k in 0..7 {
            let (i, j, _) = IJH[k];
            if i != st { continue; }
            for al in 0..2 { dp[j][al] += w.w_0[k][al]; }
        }
        for t in 1..(l - 1) {
            let rev = t >= l1;
            let mut ndp = [[0.0f64; 2]; 2];
            for pos in 0..2 { for top in 0..2 {
                let val = dp[pos][top]; if val == 0.0 { continue; }
                for k in 0..7 {
                    let (i, j, _) = IJH[k];
                    let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
                    if u == pos { ndp[v][top] += val * w.w_mid[k]; }
                }
            }}
            dp = ndp;
        }
        let rev = (l - 1) >= l1;
        for pos in 0..2 { for top in 0..2 {
            let val = dp[pos][top]; if val == 0.0 { continue; }
            for k in 0..7 {
                let (i, j, _) = IJH[k];
                let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
                if u == pos && v == st {
                    for de in 0..2 { tot[2*top + de] += val * w.w_last[k][de]; }
                }
            }
        }}
    }
    tot
}

// Fast 1D union-bound eval (100x faster than 2D!) for rapid exploration, plus exact 2D verification!
fn eval_1d_fail(w: &Weights, l1: usize, l2: usize, f_fwd: &[i32; 6], f_rev: &[i32; 6], h: &[i32; 6]) -> [f64; 4] {
    let l = l1 + l2;
    let (mut mn, mut mx) = (0i32, 0i32);
    for t in 0..l {
        let fv = if t >= l1 { f_rev } else { f_fwd };
        let (mut lo, mut hi) = (i32::MAX, i32::MIN);
        for k in 0..6 {
            let d = fv[k] - if t == 0 { h[k] } else { 0 };
            lo = lo.min(d); hi = hi.max(d);
        }
        mn += lo; mx += hi;
    }
    let off = -mn;
    let span = (mx - mn + 1) as usize;
    let mut cur = vec![0.0f64; 4 * span];
    let mut nxt = vec![0.0f64; 4 * span];
    let mut fail = [0.0f64; 4];
    for st in 0..2 {
        cur.fill(0.0);
        for k in 0..6 {
            let (i, j, _) = IJH[k];
            if i != st { continue; }
            let idx = (f_fwd[k] - h[k] + off) as usize;
            for al in 0..2 { cur[(j*2 + al)*span + idx] += w.w_0[k][al]; }
        }
        for t in 1..(l - 1) {
            let rev = t >= l1;
            let fv = if rev { f_rev } else { f_fwd };
            nxt.fill(0.0);
            for pos in 0..2 { for top in 0..2 {
                let base = (pos*2 + top)*span;
                for s in 0..span {
                    let val = cur[base + s]; if val == 0.0 { continue; }
                    for k in 0..6 {
                        let (i, j, _) = IJH[k];
                        let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
                        if u == pos {
                            nxt[(v*2 + top)*span + ((s as i32 + fv[k]) as usize)] += val * w.w_mid[k];
                        }
                    }
                }
            }}
            std::mem::swap(&mut cur, &mut nxt);
        }
        let rev = (l - 1) >= l1;
        let fv = if rev { f_rev } else { f_fwd };
        for pos in 0..2 { for k in 0..6 {
            let (i, j, _) = IJH[k];
            let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
            if u != pos || v != st { continue; }
            let lim = (-1 - fv[k] + off).min((span as i32) - 1);
            if lim < 0 { continue; }
            for top in 0..2 {
                let base = (pos*2 + top)*span;
                let mut s_f = 0.0;
                for s in 0..=(lim as usize) { s_f += cur[base + s]; }
                for de in 0..2 { fail[2*top + de] += s_f * w.w_last[k][de]; }
            }
        }}
    }
    fail
}

fn score_from_mat(m: &[f64; 4], d_dim: f64) -> f64 {
    if m[0] <= 0.0 || m[1] <= 0.0 || m[2] <= 0.0 || m[3] <= 0.0 { return 0.0; }
    let rho = 0.5 * (m[0] + m[3] + ((m[0] - m[3]).powi(2) + 4.0 * m[1] * m[2]).sqrt());
    S * rho.powf(1.0 / d_dim)
}

fn eval_2d(w: &Weights, tot: &[f64; 4], l1: usize, l2: usize, ff: &[i32; 6], fr: &[i32; 6], gf: &[i32; 6], gr: &[i32; 6], h0: &[i32; 6], h1: &[i32; 6]) -> f64 {
    let l = l1 + l2;
    let d_dim = (36 * l - 8) as f64;
    let (mut min0, mut max0, mut min1, mut max1) = (0i32, 0i32, 0i32, 0i32);
    for t in 0..l {
        let rev = t >= l1;
        let (fv, gv) = if rev { (fr, gr) } else { (ff, gf) };
        let (mut lo0, mut hi0, mut lo1, mut hi1) = (i32::MAX, i32::MIN, i32::MAX, i32::MIN);
        for k in 0..6 {
            let d0 = fv[k] - if t == 0 { h0[k] } else { 0 };
            let d1 = gv[k] - if t == 0 { h1[k] } else { 0 };
            lo0 = lo0.min(d0); hi0 = hi0.max(d0); lo1 = lo1.min(d1); hi1 = hi1.max(d1);
        }
        min0 += lo0; max0 += hi0; min1 += lo1; max1 += hi1;
    }
    let (off0, off1) = (-min0, -min1);
    let (span0, span1) = ((max0 - min0 + 1) as usize, (max1 - min1 + 1) as usize);
    let mut cur = vec![0.0f64; 4 * span0 * span1];
    let mut nxt = vec![0.0f64; 4 * span0 * span1];
    let mut fail = [0.0f64; 4];
    for st in 0..2 {
        cur.fill(0.0);
        let (mut lo0, mut hi0, mut lo1, mut hi1) = (i32::MAX, i32::MIN, i32::MAX, i32::MIN);
        for k in 0..6 {
            let (i, j, _) = IJH[k];
            if i != st { continue; }
            let (s0, s1) = (ff[k] - h0[k], gf[k] - h1[k]);
            lo0 = lo0.min(s0); hi0 = hi0.max(s0); lo1 = lo1.min(s1); hi1 = hi1.max(s1);
            for al in 0..2 { cur[((j*2 + al)*span0 + (s0 + off0) as usize)*span1 + (s1 + off1) as usize] += w.w_0[k][al]; }
        }
        for t in 1..(l - 1) {
            let rev = t >= l1;
            let (fv, gv) = if rev { (fr, gr) } else { (ff, gf) };
            let (mut nlo0, mut nhi0, mut nlo1, mut nhi1) = (i32::MAX, i32::MIN, i32::MAX, i32::MIN);
            for k in 0..6 {
                nlo0 = nlo0.min(lo0 + fv[k]); nhi0 = nhi0.max(hi0 + fv[k]);
                nlo1 = nlo1.min(lo1 + gv[k]); nhi1 = nhi1.max(hi1 + gv[k]);
            }
            for pt in 0..4 { for s0 in nlo0..=nhi0 {
                let b = (pt*span0 + (s0 + off0) as usize)*span1;
                for i in (b + (nlo1 + off1) as usize)..=(b + (nhi1 + off1) as usize) { nxt[i] = 0.0; }
            }}
            for pos in 0..2 {
                let mut tr = [(0usize, 0i32, 0i32, 0.0f64); 6];
                let mut tc = 0;
                for k in 0..6 {
                    let (i, j, _) = IJH[k];
                    let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
                    if u == pos { tr[tc] = (v, fv[k], gv[k], w.w_mid[k]); tc += 1; }
                }
                for top in 0..2 {
                    let pt = pos*2 + top;
                    for s0 in lo0..=hi0 {
                        let bs = (pt*span0 + (s0 + off0) as usize)*span1;
                        for s1 in lo1..=hi1 {
                            let val = cur[bs + (s1 + off1) as usize]; if val == 0.0 { continue; }
                            for idx in 0..tc {
                                let (v, d0, d1, wt) = tr[idx];
                                nxt[((v*2 + top)*span0 + (s0 + d0 + off0) as usize)*span1 + (s1 + d1 + off1) as usize] += val * wt;
                            }
                        }
                    }
                }
            }
            std::mem::swap(&mut cur, &mut nxt);
            lo0 = nlo0; hi0 = nhi0; lo1 = nlo1; hi1 = nhi1;
        }
        let rev = (l - 1) >= l1;
        let (fv, gv) = if rev { (fr, gr) } else { (ff, gf) };
        for pos in 0..2 { for k in 0..6 {
            let (i, j, _) = IJH[k];
            let (u, v) = if rev { (1-j, 1-i) } else { (i, j) };
            if u != pos || v != st { continue; }
            let (d0, d1) = (fv[k], gv[k]);
            for top in 0..2 {
                let pt = pos*2 + top;
                let mut sf = 0.0;
                for s0 in lo0..=hi0 {
                    let bs = (pt*span0 + (s0 + off0) as usize)*span1;
                    if s0 + d0 < 0 {
                        for s1 in lo1..=hi1 { sf += cur[bs + (s1 + off1) as usize]; }
                    } else {
                        let lim1 = (-1 - d1).min(hi1);
                        if lim1 >= lo1 { for s1 in lo1..=lim1 { sf += cur[bs + (s1 + off1) as usize]; } }
                    }
                }
                for de in 0..2 { fail[2*top + de] += sf * w.w_last[k][de]; }
            }
        }}
    }
    let m = [tot[0]-fail[0], tot[1]-fail[1], tot[2]-fail[2], tot[3]-fail[3]];
    score_from_mat(&m, d_dim)
}

fn main() {
    let w = Weights::new(161.6645, 192.7037);
    let wu_ff = [-8, -8, 6, 2, 16, 16];
    let wu_fr = [0, 6, 3, 3, 0, -6];
    let wu_gf = [0, 6, 7, -1, 0, -6];
    let wu_gr = [-8, -8, 4, 4, 16, 16];
    let wu_h0 = [2, 2, -4, 3, -3, -3];
    let wu_h1 = [13, 8, 1, 1, -6, -1];

    // Fast 1D independent optimization of test 0 (ff, fr, h0) and test 1 (gf, gr, h1) for each (L1, L2)!
    // Remember: minimizing loss1 independently and minimizing loss2 independently is 1000x faster and nearly identical to 2D!
    let mut best_2d = 0.0f64;
    let mut best_desc = String::new();

    for l1 in 10..=18 {
        for l2 in 10..=18 {
            if l1 + l2 > 34 { continue; }
            let tot = eval_tot(&w, l1, l2);
            let d_dim = (36 * (l1 + l2) - 8) as f64;

            // Optimize test 0 (minimize loss0 = sum of fail0 weighted by eigenvector ~ sum(fail0))
            let mut best0 = (f64::INFINITY, wu_ff, wu_fr, wu_h0);
            let mut best1 = (f64::INFINITY, wu_gf, wu_gr, wu_h1);

            // Try Wu baseline first
            let f0_wu = eval_1d_fail(&w, l1, l2, &wu_ff, &wu_fr, &wu_h0);
            best0.0 = f0_wu.iter().sum();
            let f1_wu = eval_1d_fail(&w, l1, l2, &wu_gf, &wu_gr, &wu_h1);
            best1.0 = f1_wu.iter().sum();

            // Sweep (a_s, b_s, c_b, d_split) + H0/H1 nullspace!
            for &(a_s, b_s) in &[(4,3),(6,4),(6,5),(8,5),(8,6),(8,7),(10,7),(10,8),(12,8),(12,9)] {
                for &c_b in &[-2, -1, 0, 1, 2] {
                    for &d_sp in &[-4, -2, 0, 2, 4] {
                        let a_vec = [-a_s, -a_s, a_s/2 + d_sp, a_s - a_s/2 - d_sp, 2*a_s, 2*a_s];
                        let b_vec = [-2*c_b, (b_s - c_b).min(2*b_s), b_s/2, b_s - b_s/2, c_b, -b_s];
                        if valid_a(&a_vec) && valid_b(&b_vec) {
                            // Test 0: fwd=a_vec, rev=b_vec
                            for &t in &[-3, -1, 1, 2, 4] {
                                for &u in &[-4, -2, 0, 2] {
                                    // H0: (t, t, u, 1-t-u, 1-2t, 1-2t) -> check valid_h0!
                                    let h0 = [t, t, u, 1 - t - u, 1 - 2*t, 1 - 2*t];
                                    if valid_h0(&h0) {
                                        let fl: f64 = eval_1d_fail(&w, l1, l2, &a_vec, &b_vec, &h0).iter().sum();
                                        if fl < best0.0 { best0 = (fl, a_vec, b_vec, h0); }
                                    }
                                }
                            }
                            // Test 1: fwd=b_vec_shifted, rev=a_vec_plain
                            let a_plain = [-a_s, -a_s, a_s/2, a_s - a_s/2, 2*a_s, 2*a_s];
                            let b_sh = [-2*c_b, (b_s - c_b).min(2*b_s), b_s/2 + d_sp, b_s - b_s/2 - d_sp, c_b, -b_s];
                            if valid_a(&a_plain) && valid_b(&b_sh) {
                                for &k4 in &[-8, -6, -4, -2, 0] {
                                    for &k5 in &[-3, -2, -1, 0, 1] {
                                        let h0_c = 1 - 2*k4;
                                        let h1_c = (1 - k4 - k5).max(1 - 2*k5);
                                        let h2_c = (1 - k5) / 2;
                                        let h3_c = (1 - k5) - h2_c;
                                        let h1 = [h0_c, h1_c, h2_c, h3_c, k4, k5];
                                        if valid_h1(&h1) {
                                            let fl: f64 = eval_1d_fail(&w, l1, l2, &b_sh, &a_plain, &h1).iter().sum();
                                            if fl < best1.0 { best1 = (fl, b_sh, a_plain, h1); }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let f0 = eval_1d_fail(&w, l1, l2, &best0.1, &best0.2, &best0.3);
            let f1 = eval_1d_fail(&w, l1, l2, &best1.1, &best1.2, &best1.3);
            let m_ub = [tot[0]-f0[0]-f1[0], tot[1]-f0[1]-f1[1], tot[2]-f0[2]-f1[2], tot[3]-f0[3]-f1[3]];
            let ub = score_from_mat(&m_ub, d_dim);
            if ub > 2.2297145 {
                let ex = eval_2d(&w, &tot, l1, l2, &best0.1, &best0.2, &best1.1, &best1.2, &best0.3, &best1.3);
                if ex > best_2d {
                    best_2d = ex;
                    best_desc = format!("L=({},{}) D={} UB={:.12} EX2D={:.12} | ff={:?} fr={:?} h0={:?} | gf={:?} gr={:?} h1={:?}",
                                        l1, l2, 36*(l1+l2)-8, ub, ex, best0.1, best0.2, best0.3, best1.1, best1.2, best1.3);
                    println!("NEW BEST :: {}", best_desc);
                }
            }
        }
    }
    println!("\nFINAL BEST WALK:\n{}", best_desc);
}
