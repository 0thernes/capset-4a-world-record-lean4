import CapSet4aRecord

namespace PalomarChallenge

theorem target_flag_table :
    CapSet4aRecord.FlagTable.checkBasicAndMass = true ∧
    CapSet4aRecord.FlagTable.checkTrianglesAndBidir = true :=
  ⟨CapSet4aRecord.FlagTable.flag_table_basic_and_mass,
   CapSet4aRecord.FlagTable.flag_table_triangles_and_bidir⟩

theorem target_pivot_code :
    CapSet4aRecord.PivotCode.checkPivotCode = true ∧
    CapSet4aRecord.PivotCode.checkBLowerBound = true :=
  ⟨CapSet4aRecord.PivotCode.pivot_code_valid_and_area,
   CapSet4aRecord.PivotCode.pivot_code_B_bound_ge_120⟩

theorem target_alphabets_7d :
    CapSet4aRecord.Alphabets7D.checkAlphabets7D = true :=
  CapSet4aRecord.Alphabets7D.alphabets_7d_certified

theorem target_walk_sync_and_bootstrap :
    CapSet4aRecord.WalkSync.checkAllAtomTriples = true ∧
    CapSet4aRecord.BootstrapCert.checkChain = true ∧
    CapSet4aRecord.BootstrapCert.checkOneRound CapSet4aRecord.BootstrapCert.round0 = true ∧
    CapSet4aRecord.BootstrapCert.checkOneRound CapSet4aRecord.BootstrapCert.round1 = true ∧
    CapSet4aRecord.BootstrapCert.checkOneRound CapSet4aRecord.BootstrapCert.round2 = true ∧
    CapSet4aRecord.BootstrapCert.checkOneRound CapSet4aRecord.BootstrapCert.round3 = true :=
  ⟨CapSet4aRecord.WalkSync.atoms27_sync_and_scores_verified,
   CapSet4aRecord.BootstrapCert.bootstrap_chain_links,
   CapSet4aRecord.BootstrapCert.bootstrap_round0_verified,
   CapSet4aRecord.BootstrapCert.bootstrap_round1_verified,
   CapSet4aRecord.BootstrapCert.bootstrap_round2_verified,
   CapSet4aRecord.BootstrapCert.bootstrap_round3_verified⟩

end PalomarChallenge
