# SPDX-License-Identifier: Apache-2.0
"""After lake build, check the exact dependencies of the named declarations."""

import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PERMITTED = {"Classical.choice", "Quot.sound", "propext"}
# Each tuple is sorted. Empty tuples denote declarations with no axioms.
EXPECTED = {
    "CapSet4aRecord.FlagTable.flag_table_basic_and_mass": (),
    "CapSet4aRecord.FlagTable.flag_table_triangles_and_bidir": (),
    "CapSet4aRecord.FlagTable.flag_table_eta_identity": (),
    "CapSet4aRecord.FlagTable.flag_table_beats_wu_v4": (),
    "CapSet4aRecord.PivotCode.pivot_code_valid_and_area": ('propext',),
    "CapSet4aRecord.PivotCode.pivot_code_B_bound_ge_120": (),
    "CapSet4aRecord.PivotCode.pivot_code_beats_wu_v3": (),
    "CapSet4aRecord.Alphabets7D.alphabets_7d_certified": ('propext',),
    "CapSet4aRecord.WalkSync.atoms27_sync_and_scores_verified": ('propext',),
    "CapSet4aRecord.WalkSync.closed_walk_synchronization": ('Classical.choice', 'Quot.sound', 'propext'),
    "CapSet4aRecord.WalkSync.perron_det_criterion": ('Quot.sound', 'propext'),
    "CapSet4aRecord.BootstrapCert.divDown_sound": ('propext',),
    "CapSet4aRecord.BootstrapCert.divUp_sound": ('Quot.sound', 'propext'),
    "CapSet4aRecord.BootstrapCert.mulDown_sound": ('propext',),
    "CapSet4aRecord.BootstrapCert.mulUp_sound": ('Quot.sound', 'propext'),
    "CapSet4aRecord.BootstrapCert.powUpFuel_sound": ('Classical.choice', 'Quot.sound', 'propext'),
    "CapSet4aRecord.BootstrapCert.powDownFuel_sound": ('Classical.choice', 'Quot.sound', 'propext'),
    "CapSet4aRecord.BootstrapCert.kronecker_slot_extract": ('propext',),
    "CapSet4aRecord.BootstrapCert.kronecker_shifts_faithful": (),
    "CapSet4aRecord.BootstrapCert.bootstrap_chain_links": (),
    "CapSet4aRecord.BootstrapCert.bootstrap_round0_verified": ('propext',),
    "CapSet4aRecord.BootstrapCert.bootstrap_round1_verified": ('propext',),
    "CapSet4aRecord.BootstrapCert.bootstrap_round2_verified": ('propext',),
    "CapSet4aRecord.BootstrapCert.bootstrap_round3_verified": ('propext',),
    "CapSet4aRecord.BootstrapCert.beats_gu_and_wu_v4": (),
    "CapSet4aRecord.master_capset_4a_world_record_certificate": ('propext',),
    "PalomarChallenge.target_flag_table": (),
    "PalomarChallenge.target_pivot_code": ('propext',),
    "PalomarChallenge.target_alphabets_7d": ('propext',),
    "PalomarChallenge.target_walk_sync_and_bootstrap": ('propext',),
    "CapSet4aRecord.PivotCode.low_step": ('Classical.choice', 'Quot.sound', 'propext'),
    "CapSet4aRecord.PivotCode.base_matches_table": (),
    "CapSet4aRecord.PivotCode.kept_step": ('Classical.choice', 'Quot.sound', 'propext'),
    "CapSet4aRecord.PivotCode.pivot_tail_uniform": ('Classical.choice', 'Quot.sound', 'propext'),
}
TARGETS = (
    "PalomarChallenge.target_flag_table",
    "PalomarChallenge.target_pivot_code",
    "PalomarChallenge.target_alphabets_7d",
    "PalomarChallenge.target_walk_sync_and_bootstrap",
)
REPORT = re.compile(
    r"'([A-Za-z0-9_.]+)'\s+(?:depends\s+on\s+axioms:\s*\[([^\]]+)\]"
    r"|does\s+not\s+depend\s+on\s+any\s+axioms)"
)


def verify(text):
    """Reject unknown, missing, repeated or malformed reports, including wrapped lines."""
    seen = set()
    end = 0
    for match in REPORT.finditer(text):
        if text[end:match.start()].strip():
            raise ValueError(f"unexpected output near {text[end:end+100]!r}")
        end = match.end()
        name, deps = match.groups()
        if name not in EXPECTED or name in seen:
            raise ValueError(f"unexpected or repeated declaration {name}")
        actual = tuple(sorted(a.strip() for a in deps.split(","))) if deps else ()
        if set(actual) - PERMITTED or actual != EXPECTED[name]:
            raise ValueError(f"{name} expected {EXPECTED[name]}, got {actual}")
        seen.add(name)
    if text[end:].strip():
        raise ValueError(f"unexpected output near {text[end:end+100]!r}")
    if seen != EXPECTED.keys():
        raise ValueError(f"missing reports for {sorted(EXPECTED.keys() - seen)}")


def main():
    config = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    if sorted(config["theorem_names"]) != sorted(TARGETS) or not set(TARGETS) <= EXPECTED.keys():
        raise ValueError("comparator target list changed")
    if sorted(config["permitted_axioms"]) != sorted(PERMITTED):
        raise ValueError("comparator axiom policy changed")
    source = (ROOT / "VerifyAxioms.lean").read_text(encoding="utf-8")
    commands = re.findall(r"^#print axioms (\S+)", source, re.MULTILINE)
    if sorted(commands) != sorted(EXPECTED):
        raise ValueError("VerifyAxioms.lean declaration list changed")
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
    )
    print(run.stdout, end="")
    run.check_returncode()
    verify(run.stdout)
    verify((ROOT / "AXIOMS.txt").read_text(encoding="utf-8"))
    print(f"Verified {len(EXPECTED)} exact dependency reports including {len(TARGETS)} comparator targets.")


if __name__ == "__main__":
    main()
