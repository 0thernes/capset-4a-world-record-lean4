import CapSet4aRecord.FlagTable
import CapSet4aRecord.PivotCode
import CapSet4aRecord.Alphabets7D
import CapSet4aRecord.WalkSync
import CapSet4aRecord.BootstrapCert

/-!
# CapSet4aRecord — Finite checks for the `4a` cap-set construction (`C_4 > 2.2297148816`)

The master theorem checks finite predicates and uses only `propext`.
Three auxiliary lemmas depend on `Classical.choice`. The asymptotic
transfer argument is outside this declaration.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
-/

namespace CapSet4aRecord

theorem master_capset_4a_world_record_certificate :
    FlagTable.checkBasicAndMass = true ∧
    FlagTable.checkTrianglesAndBidir = true ∧
    PivotCode.checkPivotCode = true ∧
    PivotCode.checkBLowerBound = true ∧
    Alphabets7D.checkAlphabets7D = true ∧
    WalkSync.checkAllAtomTriples = true ∧
    BootstrapCert.checkChain = true ∧
    BootstrapCert.checkOneRound BootstrapCert.round0 = true ∧
    BootstrapCert.checkOneRound BootstrapCert.round1 = true ∧
    BootstrapCert.checkOneRound BootstrapCert.round2 = true ∧
    BootstrapCert.checkOneRound BootstrapCert.round3 = true :=
  ⟨FlagTable.flag_table_basic_and_mass,
   FlagTable.flag_table_triangles_and_bidir,
   PivotCode.pivot_code_valid_and_area,
   PivotCode.pivot_code_B_bound_ge_120,
   Alphabets7D.alphabets_7d_certified,
   WalkSync.atoms27_sync_and_scores_verified,
   BootstrapCert.bootstrap_chain_links,
   BootstrapCert.bootstrap_round0_verified,
   BootstrapCert.bootstrap_round1_verified,
   BootstrapCert.bootstrap_round2_verified,
   BootstrapCert.bootstrap_round3_verified⟩

end CapSet4aRecord
