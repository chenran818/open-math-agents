import OMAReductions.R_oeis_a223088_R1

-- Step oeis-a223088.R1.H1: hypothesis H1 of reduction oeis-a223088.R1
-- Credit: @chenran818
-- H1 := ∀ n : ℕ, n ≤ 300 → 2 ≤ n → a n ≠ a 1

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn h2
  exact (by decide +kernel : ∀ m ∈ Finset.Icc 2 300,
    OMA.S_oeis_a223088.a m ≠ OMA.S_oeis_a223088.a 1) n (Finset.mem_Icc.mpr ⟨h2, hn⟩)
