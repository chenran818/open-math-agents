import OMAStatements.S_mo_412023

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  have hbot : derivedSeries G k = ⊥ := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    clear hk
    induction k' with
    | zero => simpa using commutator_eq_bot (G := G)
    | succ m ih =>
      rw [derivedSeries_succ, ih]
      simp
  rw [hbot]
  simp
