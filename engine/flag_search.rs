use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Write};
use std::time::Instant;

struct Rng(u64);
impl Rng {
    #[inline]
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    #[inline]
    fn next_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }
    #[inline]
    fn gen_range(&mut self, n: usize) -> usize {
        (self.next_u64() as usize) % n
    }
}

#[derive(Clone, Copy)]
struct Clause {
    len: u8,
    v: [u32; 3],
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 4 {
        eprintln!("Usage: flag_search <instance.txt> <out.txt> <seconds> [seed]");
        std::process::exit(1);
    }
    let in_path = &args[1];
    let out_path = &args[2];
    let max_sec: f64 = args[3].parse().unwrap();
    let seed: u64 = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(42).max(1);

    let f = File::open(in_path).expect("open instance");
    let mut lines = BufReader::new(f).lines();
    let header = lines.next().unwrap().unwrap();
    let mut it = header.split_whitespace();
    let n: usize = it.next().unwrap().parse().unwrap();
    let m: usize = it.next().unwrap().parse().unwrap();
    let scale: f64 = it.next().unwrap().parse().unwrap();

    let mut w = vec![0i64; n];
    for i in 0..n {
        w[i] = lines.next().unwrap().unwrap().trim().parse().unwrap();
    }
    let mut clauses = Vec::with_capacity(m);
    let mut v2c: Vec<Vec<u32>> = vec![Vec::new(); n];
    for c in 0..m {
        let line = lines.next().unwrap().unwrap();
        let mut it = line.split_whitespace();
        let len: u8 = it.next().unwrap().parse().unwrap();
        let mut v = [0u32; 3];
        for j in 0..(len as usize) {
            let x: u32 = it.next().unwrap().parse().unwrap();
            v[j] = x;
            v2c[x as usize].push(c as u32);
        }
        clauses.push(Clause { len, v });
    }

    let mut by_wt: Vec<usize> = (0..n).collect();
    by_wt.sort_unstable_by(|&a, &b| w[b].cmp(&w[a]));
    let nonzero: Vec<usize> = (0..n).filter(|&i| w[i] > 0).collect();

    let mut rng = Rng(seed ^ 0x9e3779b97f4a7c15);
    let mut in_sol = vec![0u8; n];
    let mut best_in = vec![0u8; n];
    let mut ccnt = vec![0u8; m];
    let mut cur_mass: i64 = 0;
    let mut best_mass: i64 = 0;

    let mut tabu = vec![0i32; n];
    let mut mark_stamp = vec![0i32; n];
    let mut stamp: i32 = 1;
    let mut eject: Vec<usize> = Vec::with_capacity(64);

    let t0 = Instant::now();
    let mut iter: i32 = 0;
    let mut restarts: i32 = 0;

    let max_w = w[by_wt[0]] as f64;
    let t_init = max_w * 0.14;
    let t_min = max_w * 0.0003;

    while t0.elapsed().as_secs_f64() < max_sec {
        restarts += 1;
        in_sol.fill(0);
        ccnt.fill(0);
        tabu.fill(0);
        cur_mass = 0;

        if restarts == 1 {
            for &u in &by_wt {
                if in_sol[u] == 0 && v2c[u].iter().all(|&c| ccnt[c as usize] + 1 < clauses[c as usize].len) {
                    in_sol[u] = 1;
                    cur_mass += w[u];
                    for &c in &v2c[u] { ccnt[c as usize] += 1; }
                }
            }
        } else {
            if restarts % 2 == 0 && best_mass > 0 {
                let drop_p = 0.12 + 0.30 * rng.next_f64();
                for i in 0..n {
                    if best_in[i] == 1 && rng.next_f64() > drop_p {
                        in_sol[i] = 1;
                        cur_mass += w[i];
                        for &c in &v2c[i] { ccnt[c as usize] += 1; }
                    }
                }
            }
            let mut scored: Vec<(f64, usize)> = Vec::with_capacity(n);
            for u in 0..n {
                if in_sol[u] == 0 && w[u] > 0 {
                    scored.push(((w[u] as f64) * (0.70 + 0.60 * rng.next_f64()), u));
                }
            }
            scored.sort_unstable_by(|a, b| b.0.total_cmp(&a.0));
            for &(_, u) in &scored {
                if v2c[u].iter().all(|&c| ccnt[c as usize] + 1 < clauses[c as usize].len) {
                    in_sol[u] = 1;
                    cur_mass += w[u];
                    for &c in &v2c[u] { ccnt[c as usize] += 1; }
                }
            }
        }

        if cur_mass > best_mass {
            best_mass = cur_mass;
            best_in.copy_from_slice(&in_sol);
            let cnt: usize = best_in.iter().map(|&b| b as usize).sum();
            println!("  [t={:.2}s r={}] NEW BEST mass={} eta={:.12} |E|={}",
                     t0.elapsed().as_secs_f64(), restarts, best_mass, (best_mass as f64) * scale, cnt);
        }

        let mut no_improve = 0;
        let max_steps = 40000;
        let max_no_improve = 5000;

        for step in 0..max_steps {
            if no_improve >= max_no_improve { break; }
            if (step & 1023) == 0 && t0.elapsed().as_secs_f64() >= max_sec { break; }
            iter += 1;
            let frac = ((step as f64) / 30000.0).min(1.0);
            let temp = t_init * (t_min / t_init).powf(frac);

            let mut best_u: i32 = -1;
            let mut best_delta: i64 = i64::MIN / 4;
            let samples = 36;

            for _ in 0..samples {
                let u = nonzero[rng.gen_range(nonzero.len())];
                if in_sol[u] == 1 { continue; }
                let is_tabu = tabu[u] > iter;

                stamp += 1;
                if stamp == i32::MAX - 2 {
                    mark_stamp.fill(0);
                    stamp = 1;
                }
                let mut loss: i64 = 0;
                for &ci in &v2c[u] {
                    let cl = &clauses[ci as usize];
                    if ccnt[ci as usize] + 1 < cl.len { continue; }
                    if cl.len == 2 {
                        let o = if cl.v[0] as usize == u { cl.v[1] as usize } else { cl.v[0] as usize };
                        if mark_stamp[o] != stamp {
                            mark_stamp[o] = stamp;
                            loss += w[o];
                        }
                    } else {
                        let mut o1 = usize::MAX;
                        let mut o2 = usize::MAX;
                        for j in 0..3 {
                            let x = cl.v[j] as usize;
                            if x != u {
                                if o1 == usize::MAX { o1 = x; } else { o2 = x; }
                            }
                        }
                        if mark_stamp[o1] == stamp || mark_stamp[o2] == stamp { continue; }
                        let pick = if w[o1] < w[o2] { o1 } else if w[o2] < w[o1] { o2 } else if (rng.next_u64() & 1) == 0 { o1 } else { o2 };
                        mark_stamp[pick] = stamp;
                        loss += w[pick];
                    }
                }
                let delta = w[u] - loss;
                if is_tabu && cur_mass + delta <= best_mass { continue; }
                if delta > best_delta {
                    best_delta = delta;
                    best_u = u as i32;
                }
            }

            if best_u < 0 { continue; }
            let accept = best_delta >= 0 || rng.next_f64() < ((best_delta as f64) / temp.max(1.0)).exp();
            if accept {
                let u = best_u as usize;
                stamp += 1;
                eject.clear();
                for &ci in &v2c[u] {
                    let cl = &clauses[ci as usize];
                    if ccnt[ci as usize] + 1 < cl.len { continue; }
                    if cl.len == 2 {
                        let o = if cl.v[0] as usize == u { cl.v[1] as usize } else { cl.v[0] as usize };
                        if mark_stamp[o] != stamp {
                            mark_stamp[o] = stamp;
                            eject.push(o);
                        }
                    } else {
                        let mut o1 = usize::MAX;
                        let mut o2 = usize::MAX;
                        for j in 0..3 {
                            let x = cl.v[j] as usize;
                            if x != u {
                                if o1 == usize::MAX { o1 = x; } else { o2 = x; }
                            }
                        }
                        if mark_stamp[o1] == stamp || mark_stamp[o2] == stamp { continue; }
                        let pick = if w[o1] < w[o2] { o1 } else { o2 };
                        mark_stamp[pick] = stamp;
                        eject.push(pick);
                    }
                }
                for &e in &eject {
                    in_sol[e] = 0;
                    cur_mass -= w[e];
                    for &c in &v2c[e] { ccnt[c as usize] -= 1; }
                    tabu[e] = iter + 7 + (rng.next_u64() % 13) as i32;
                }
                in_sol[u] = 1;
                cur_mass += w[u];
                for &c in &v2c[u] { ccnt[c as usize] += 1; }

                // Greedy repair on neighbors of ejected vars (sorted by weight!)
                let mut cands: Vec<usize> = Vec::new();
                stamp += 1;
                for &e in &eject {
                    for &ci in &v2c[e] {
                        let cl = &clauses[ci as usize];
                        for j in 0..(cl.len as usize) {
                            let cand = cl.v[j] as usize;
                            if in_sol[cand] == 0 && w[cand] > 0 && mark_stamp[cand] != stamp {
                                mark_stamp[cand] = stamp;
                                cands.push(cand);
                            }
                        }
                    }
                }
                cands.sort_unstable_by(|&a, &b| w[b].cmp(&w[a]));
                for cand in cands {
                    if v2c[cand].iter().all(|&c| ccnt[c as usize] + 1 < clauses[c as usize].len) {
                        in_sol[cand] = 1;
                        cur_mass += w[cand];
                        for &c in &v2c[cand] { ccnt[c as usize] += 1; }
                    }
                }

                if cur_mass > best_mass {
                    best_mass = cur_mass;
                    best_in.copy_from_slice(&in_sol);
                    no_improve = 0;
                    let cnt: usize = best_in.iter().map(|&b| b as usize).sum();
                    println!("  [t={:.2}s r={} step={}] NEW BEST mass={} eta={:.12} |E|={}",
                             t0.elapsed().as_secs_f64(), restarts, step, best_mass, (best_mass as f64) * scale, cnt);
                } else {
                    no_improve += 1;
                }
            } else {
                no_improve += 1;
            }
        }
    }

    // Strict self-verification
    let mut chk: i64 = 0;
    for i in 0..n { if best_in[i] == 1 { chk += w[i]; } }
    for cl in &clauses {
        let mut s = 0u8;
        for j in 0..(cl.len as usize) { s += best_in[cl.v[j] as usize]; }
        assert!(s < cl.len, "INTERNAL VERIFY FAIL");
    }
    assert_eq!(chk, best_mass);

    let mut fout = File::create(out_path).expect("create out");
    writeln!(fout, "{}", best_mass).unwrap();
    for i in 0..n {
        if best_in[i] == 1 {
            writeln!(fout, "{}", i).unwrap();
        }
    }
    let cnt: usize = best_in.iter().map(|&b| b as usize).sum();
    println!("DONE: verified mass={} eta={:.12} |E|={} restarts={}",
             best_mass, (best_mass as f64) * scale, cnt, restarts);
}
