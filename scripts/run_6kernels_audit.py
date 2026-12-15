#!/usr/bin/env python3
"""
6-Kernel Independent Verification Harness for Pillar 5 (CapSet4aRecord / PalomarSolution).
Runs sequentially:
  1. lean (lake build + VerifyAxioms)
  2. leanchecker-paranoid --fresh
  3. lean4lean --fresh
  4. con-leche (via leanexport)
  5. con-ron (via leanexport)
  6. nanoda_bin (via leanexport + strict permitted_axioms)
Saves JSON receipt to kernel_audit_6kernels.json.
"""
import json, os, subprocess, sys, tempfile, time
from pathlib import Path

TOOLCHAIN_BIN = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin")
TOOLCHAIN_LIB = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\lib\lean")
PROJ = Path(__file__).resolve().parent.parent

EXPORT_DECLS = [
    "PalomarChallenge.target_flag_table",
    "PalomarChallenge.target_pivot_code",
    "PalomarChallenge.target_alphabets_7d",
    "PalomarChallenge.target_walk_sync_and_bootstrap",
    "CapSet4aRecord.master_capset_4a_world_record_certificate",
    "CapSet4aRecord.WalkSync.closed_walk_synchronization",
    "CapSet4aRecord.WalkSync.perron_det_criterion",
    "CapSet4aRecord.BootstrapCert.divDown_sound",
    "CapSet4aRecord.BootstrapCert.divUp_sound",
    "CapSet4aRecord.BootstrapCert.mulDown_sound",
    "CapSet4aRecord.BootstrapCert.mulUp_sound",
    "CapSet4aRecord.BootstrapCert.powUpFuel_sound",
    "CapSet4aRecord.BootstrapCert.powDownFuel_sound",
    "CapSet4aRecord.BootstrapCert.kronecker_slot_extract",
    "CapSet4aRecord.BootstrapCert.kronecker_shifts_faithful",
]

def run_cmd(cmd, env, timeout=1800, stdout_file=None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, "", p.stderr.decode("utf-8", errors="replace"), time.time() - t0
    p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", errors="replace"), p.stderr.decode("utf-8", errors="replace"), time.time() - t0

def main():
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    build_lib = PROJ / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = f"{build_lib}{os.pathsep}{TOOLCHAIN_LIB}"
    permitted = ["propext", "Classical.choice", "Quot.sound"]

    results = {}
    print(f"=== 6-KERNEL AUDIT: {PROJ.name} (module: PalomarSolution) ===", flush=True)

    # 1. lean (lake build)
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "build", "CapSet4aRecord", "PalomarSolution", "VerifyAxioms"], env)
    results["1_lean_lake_build"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [1/6] lean (lake build):       {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out + "\n" + err)
        sys.exit(1)

    # Axiom audit
    rc_ax, out_ax, err_ax, dt_ax = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "env", "lean", "VerifyAxioms.lean"], env)
    ax_lines = [ln.strip() for ln in out_ax.splitlines() if ln.strip().startswith("'")]
    forbidden = [ln for ln in ax_lines if any(bad in ln for bad in ("sorryAx", "ofReduceBool", "trustCompiler"))]
    ax_ok = (rc_ax == 0 and len(ax_lines) == 30 and not forbidden)
    results["axiom_audit"] = {"ok": ax_ok, "count": len(ax_lines), "forbidden": forbidden, "sec": round(dt_ax, 2)}
    print(f"  [axioms] VerifyAxioms.lean:    {'PASS' if ax_ok else 'FAIL'} ({len(ax_lines)}/30 theorems, {dt_ax:.2f}s)", flush=True)
    if not ax_ok:
        print(out_ax + "\n" + err_ax)
        sys.exit(1)

    # 2. leanchecker-paranoid
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "PalomarSolution"], env)
    results["2_leanchecker_paranoid"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [2/6] leanchecker-paranoid:    {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out[:600] + "\n" + err[:600])

    # 3. lean4lean
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "lean4lean.exe"), "--fresh", "PalomarSolution"], env)
    results["3_lean4lean"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
    print(f"  [3/6] lean4lean:               {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
    if rc != 0:
        print(out[:600] + "\n" + err[:600])

    # Export targeted decls once via leanexport
    with tempfile.TemporaryDirectory() as tmpd:
        export_path = Path(tmpd) / "PalomarSolution.export"
        ex_cmd = [str(TOOLCHAIN_BIN / "leanexport.exe"), "PalomarSolution", "--"] + EXPORT_DECLS
        rc_ex, _, err_ex, dt_ex = run_cmd(ex_cmd, env, stdout_file=str(export_path))
        if rc_ex != 0:
            print(f"  [EXPORT FAIL] rc={rc_ex}: {err_ex[:600]}", flush=True)
            sys.exit(1)
        sz = export_path.stat().st_size
        results["leanexport"] = {"ok": sz >= 500, "bytes": sz, "sec": round(dt_ex, 2), "decls": len(EXPORT_DECLS)}
        print(f"  [export] leanexport:           OK ({sz:,} bytes, {dt_ex:.2f}s)", flush=True)

        # 4. con-leche
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), str(export_path)], env)
        results["4_con_leche"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [4/6] con-leche:               {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out[:600] + "\n" + err[:600])

        # 5. con-ron
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), str(export_path)], env)
        results["5_con_ron"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [5/6] con-ron:                 {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out[:600] + "\n" + err[:600])

        # 6. nanoda_bin
        cfg_path = Path(tmpd) / "nanoda.json"
        cfg_path.write_text(json.dumps({
            "export_file_path": str(export_path),
            "use_stdin": False,
            "permitted_axioms": permitted,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_decl_names": [],
            "pp_options": {"all": False},
            "pp_to_stdout": False,
            "print_success_message": True,
        }, indent=2), encoding="utf-8")
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(cfg_path)], env)
        results["6_nanoda_bin"] = {"ok": rc == 0, "rc": rc, "sec": round(dt, 2)}
        print(f"  [6/6] nanoda_bin:              {'PASS' if rc == 0 else 'FAIL'} ({dt:.2f}s)", flush=True)
        if rc != 0:
            print(out[:600] + "\n" + err[:600])

    kernel_keys = [k for k in results if k[0].isdigit()]
    ok_cnt = sum(1 for k in kernel_keys if results[k]["ok"])
    all_ok = (ok_cnt == 6 and results["axiom_audit"]["ok"])
    summary = {
        "project": PROJ.name,
        "toolchain": "leanprover/lean4:v4.35.0",
        "module": "PalomarSolution",
        "exported_decls": EXPORT_DECLS,
        "permitted_axioms": permitted,
        "kernels_passed": ok_cnt,
        "kernels_total": 6,
        "all_ok": all_ok,
        "results": results,
    }
    out_file = PROJ / "kernel_audit_6kernels.json"
    out_file.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"=== RESULT: {ok_cnt}/6 KERNELS PASSED ({'ALL PASS' if all_ok else 'FAILED'}) -> {out_file} ===", flush=True)
    sys.exit(0 if all_ok else 1)

if __name__ == "__main__":
    main()
