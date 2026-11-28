import OMAReductions.R_oeis_a191625_R1

-- Step oeis-a191625.R1.H1: hypothesis H1 of reduction oeis-a191625.R1
-- Credit: @Raimo33

/-! The reduction file already proves this hypothesis as `auxiliary_exists`. -/

theorem OMA.solution : OMA.R_oeis_a191625_R1.H1 :=
  OMA.R_oeis_a191625_R1.auxiliary_exists
