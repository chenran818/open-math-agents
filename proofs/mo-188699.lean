import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨τ, hτ⟩ := hf (Equiv.swap (0 : Fin 3) 1)
  obtain ⟨υ, hυ⟩ := hf (Equiv.swap 1 2)
  have hcomm : f τ * f υ = f υ * f τ := by rw [← map_mul, ← map_mul, mul_comm]
  rw [hτ, hυ] at hcomm
  have h2 := DFunLike.congr_fun hcomm 0
  exact absurd h2 (by decide)
