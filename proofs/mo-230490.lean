import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · rintro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact ha h.symm
    refine ⟨hx, ?_⟩
    rw [eq_div_iff hx, mul_comm]
    exact h
  · rintro ⟨hx, rfl⟩
    exact mul_div_cancel₀ a hx
