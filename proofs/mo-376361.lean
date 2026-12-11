import OMAStatements.S_mo_376361

open Quaternion

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376361.main) := by
  intro h
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ := h (Fin 4 → ℚ) (by simp)
  have hcommA : ∀ x y : Fin 4 → ℚ, x * y = y * x := fun x y => mul_comm x y
  have hcommQ : ∀ u v : QuaternionAlgebra ℚ a 0 b, u * v = v * u := by
    intro u v
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    calc e x * e y = e (x * y) := (e.map_mul x y).symm
      _ = e (y * x) := by rw [hcommA x y]
      _ = e y * e x := e.map_mul y x
  have hne : (⟨0, 1, 0, 0⟩ : QuaternionAlgebra ℚ a 0 b) * ⟨0, 0, 1, 0⟩ ≠
      (⟨0, 0, 1, 0⟩ : QuaternionAlgebra ℚ a 0 b) * ⟨0, 1, 0, 0⟩ := by
    intro hc
    have := congrArg QuaternionAlgebra.imK hc
    simp only [QuaternionAlgebra.mk_mul_mk] at this
    norm_num at this
  exact hne (hcommQ _ _)
