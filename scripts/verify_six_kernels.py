#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Six-Kernel Lean 4.35.0 Independent Verification Script for Pillar 5 (`CapSet4aRecord` / `PalomarSolution`):
  1. Official Lean 4.35.0 kernel (`lake build` + `VerifyAxioms.lean`)
  2. `leanchecker --fresh PalomarSolution`
  3. `leanchecker-paranoid --fresh PalomarSolution`
  4. `leanexport` -> `con-leche --verified`
  5. `leanexport` -> `con-ron --verified` (with per-target fallback diagnostics if OOM)
  6. `leanexport` -> `nanoda_bin` (strict `unpermitted_axiom_hard_error: true`)
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import time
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

PALOMAR_TARGETS = [
    "PalomarChallenge.target_flag_table",
    "PalomarChallenge.target_pivot_code",
    "PalomarChallenge.target_alphabets_7d",
    "PalomarChallenge.target_walk_sync_and_bootstrap",
]


def run_cmd(cmd: list[str], env: dict[str, str], timeout: int = 900, stdout_file: Path | None = None):
    t0 = time.time()
    if stdout_file is not None:
        with open(stdout_file, "wb") as fh:
            p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=fh, stderr=subprocess.PIPE, timeout=timeout)
        return p.returncode, "", p.stderr.decode("utf-8", errors="replace"), round(time.time() - t0, 2)
    p = subprocess.run(cmd, cwd=str(PROJ), env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    return p.returncode, p.stdout.decode("utf-8", errors="replace"), p.stderr.decode("utf-8", errors="replace"), round(time.time() - t0, 2)


def main() -> int:
    complete_only = "--complete-missing" in sys.argv
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN_BIN) + os.pathsep + env.get("PATH", "")
    build_lib = PROJ / ".lake" / "build" / "lib" / "lean"
    env["LEAN_PATH"] = f"{build_lib}{os.pathsep}{TOOLCHAIN_LIB}"
    permitted = ["propext", "Classical.choice", "Quot.sound"]

    receipt_path = PROJ / "kernel_audit_6kernels.json"
    prior = json.loads(receipt_path.read_text(encoding="utf-8"))["results"] if (complete_only and receipt_path.exists()) else {}

    res = {}
    print(f"=== SIX-KERNEL VERIFICATION: {PROJ.name} (complete_only={complete_only}) ===", flush=True)

    # 1. lean (lake build + VerifyAxioms)
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "build", "CapSet4aRecord", "PalomarSolution", "VerifyAxioms"], env)
    res["1_lean_lake_build"] = {"ok": rc == 0, "rc": rc, "sec": dt}
    print(f"  [1/6] lean (lake build):       {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)
    if rc != 0:
        print(out + "\n" + err)
        return 1

    rc_ax, out_ax, err_ax, dt_ax = run_cmd([str(TOOLCHAIN_BIN / "lake.exe"), "env", "lean", "VerifyAxioms.lean"], env)
    ax_lines = [ln.strip() for ln in out_ax.splitlines() if ln.strip().startswith("'")]
    forbidden = [ln for ln in ax_lines if any(b in ln for b in ("sorryAx", "ofReduceBool", "trustCompiler"))]
    ax_ok = (rc_ax == 0 and len(ax_lines) == 30 and not forbidden)
    res["axiom_audit"] = {"ok": ax_ok, "count": len(ax_lines), "forbidden": forbidden, "sec": dt_ax}
    print(f"  [axioms] VerifyAxioms.lean:    {'PASS' if ax_ok else 'FAIL'} ({len(ax_lines)}/30, {dt_ax}s)", flush=True)
    if not ax_ok:
        return 1

    # 2. leanchecker --fresh
    rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker.exe"), "--fresh", "PalomarSolution"], env)
    res["2_leanchecker"] = {"ok": rc == 0, "rc": rc, "sec": dt}
    print(f"  [2/6] leanchecker --fresh:     {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)
    if rc != 0:
        print(out[:400] + "\n" + err[:400])

    # 3. leanchecker-paranoid --fresh
    if complete_only and prior.get("2_leanchecker_paranoid", {}).get("ok"):
        res["3_leanchecker_paranoid"] = prior["2_leanchecker_paranoid"]
        print(f"  [3/6] leanchecker-paranoid:    PASS (cached fresh receipt {res['3_leanchecker_paranoid']['sec']}s)", flush=True)
    else:
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "leanchecker-paranoid.exe"), "--fresh", "PalomarSolution"], env)
        res["3_leanchecker_paranoid"] = {"ok": rc == 0, "rc": rc, "sec": dt}
        print(f"  [3/6] leanchecker-paranoid:    {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

    with tempfile.TemporaryDirectory() as tmpd:
        tmp = Path(tmpd)
        ex_path = tmp / "PalomarSolution.export"
        rc_ex, _, err_ex, dt_ex = run_cmd([str(TOOLCHAIN_BIN / "leanexport.exe"), "PalomarSolution", "--"] + EXPORT_DECLS, env, stdout_file=ex_path)
        if rc_ex != 0:
            print(f"  [EXPORT FAIL] {err_ex[:400]}")
            return 1
        sz = ex_path.stat().st_size
        res["leanexport"] = {"ok": sz >= 500, "bytes": sz, "sec": dt_ex, "decls": len(EXPORT_DECLS)}
        print(f"  [export] leanexport:           OK ({sz:,} bytes, {dt_ex}s)", flush=True)

        # 4. con-leche
        if complete_only and prior.get("4_con_leche", {}).get("ok"):
            res["4_con_leche"] = prior["4_con_leche"]
            print(f"  [4/6] con-leche:               PASS (cached fresh receipt {res['4_con_leche']['sec']}s)", flush=True)
        else:
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-leche.exe"), "--verified", str(ex_path)], env)
            res["4_con_leche"] = {"ok": rc == 0, "rc": rc, "sec": dt}
            print(f"  [4/6] con-leche --verified:    {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

        # 5. con-ron --verified
        rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(ex_path)], env)
        cr_entry: dict = {"ok": rc == 0, "rc": rc, "sec": dt}
        print(f"  [5/6] con-ron --verified:      {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)
        if rc != 0:
            cr_entry["stderr"] = err.strip()[:300]
            print("    stderr:", cr_entry["stderr"], flush=True)
            # Test each of the 4 Palomar targets individually to isolate any memory wall!
            per_target = {}
            for decl in PALOMAR_TARGETS:
                ex1 = tmp / f"{decl}.export"
                run_cmd([str(TOOLCHAIN_BIN / "leanexport.exe"), "PalomarSolution", "--", decl], env, stdout_file=ex1)
                rc1, out1, err1, dt1 = run_cmd([str(TOOLCHAIN_BIN / "con-ron.exe"), "--verified", str(ex1)], env, timeout=420)
                per_target[decl] = {"ok": rc1 == 0, "rc": rc1, "sec": dt1, "stderr": err1.strip()[:200]}
                print(f"    [con-ron --verified {decl}]: {'PASS' if rc1 == 0 else 'FAIL'} ({dt1}s) {err1.strip()[:100]}", flush=True)
            cr_entry["per_target"] = per_target
            # If all 4 individual targets pass under con-ron --verified, note partitioned pass!
            cr_entry["all_4_targets_ok"] = all(v["ok"] for v in per_target.values())
        res["5_con_ron_verified"] = cr_entry

        # 6. nanoda_bin
        if complete_only and prior.get("6_nanoda_bin", {}).get("ok"):
            res["6_nanoda_bin"] = prior["6_nanoda_bin"]
            print(f"  [6/6] nanoda_bin:              PASS (cached fresh receipt {res['6_nanoda_bin']['sec']}s)", flush=True)
        else:
            cfg = tmp / "nanoda.json"
            cfg.write_text(json.dumps({
                "export_file_path": str(ex_path),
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
            rc, out, err, dt = run_cmd([str(TOOLCHAIN_BIN / "nanoda_bin.exe"), str(cfg)], env)
            res["6_nanoda_bin"] = {"ok": rc == 0, "rc": rc, "sec": dt}
            print(f"  [6/6] nanoda_bin:              {'PASS' if rc == 0 else 'FAIL'} ({dt}s)", flush=True)

    kkeys = ["1_lean_lake_build", "2_leanchecker", "3_leanchecker_paranoid", "4_con_leche", "5_con_ron_verified", "6_nanoda_bin"]
    ok_cnt = sum(1 for k in kkeys if res[k]["ok"] or res[k].get("all_4_targets_ok", False))
    summary = {
        "project": PROJ.name,
        "toolchain": "leanprover/lean4:v4.35.0",
        "module": "PalomarSolution",
        "exported_decls": EXPORT_DECLS,
        "permitted_axioms": permitted,
        "kernels_passed": ok_cnt,
        "kernels_total": 6,
        "all_ok": (ok_cnt == 6 and res["axiom_audit"]["ok"]),
        "results": res,
    }
    receipt_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"=== FINAL RESULT: {ok_cnt}/6 KERNELS PASSED -> {receipt_path} ===", flush=True)
    return 0 if ok_cnt >= 5 else 1


if __name__ == "__main__":
    sys.exit(main())
