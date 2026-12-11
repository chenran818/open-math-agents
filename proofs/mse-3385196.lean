import OMAStatements.S_mse_3385196

theorem OMA.solution : type_of% @OMA.S_mse_3385196.main := by
  intro S hS k hk
  have hse : (0:ℚ) < S := by exact_mod_cast hS
  have hsim : OMA.S_mse_3385196.similarity 1 (2*S) = (2*(S:ℚ)+1)/(4*(S:ℚ)) := by
    unfold OMA.S_mse_3385196.similarity
    have hg : Nat.gcd 1 (2*S) = 1 := Nat.gcd_one_left (2*S)
    rw [hg]
    push_cast
    ring
  rw [hsim] at hk
  rw [div_div_eq_mul_div] at hk
  have hS0 : (S:ℚ) ≠ 0 := ne_of_gt hse
  have hden : (2*(S:ℚ)+1) ≠ 0 := by positivity
  have h2 : (S:ℚ) * (4*S) = (k:ℚ) * (2*(S:ℚ)+1) := by
    field_simp at hk
    linarith
  have hk_lt : (k:ℚ) < 2*(S:ℚ) := by
    nlinarith [h2, hse]
  have hk_gt : 2*(S:ℚ) - 1 < (k:ℚ) := by
    nlinarith [h2, hse]
  have hk_lt' : k < 2*S := by exact_mod_cast hk_lt
  have hk_gt' : 2*S - 1 < k := by
    have hS1 : 1 ≤ 2*S := by omega
    have hcast : ((2*S - 1 : ℕ) : ℚ) = 2*(S:ℚ) - 1 := by
      rw [Nat.cast_sub hS1]
      push_cast
      ring
    have hq : ((2*S - 1 : ℕ) : ℚ) < (k:ℚ) := by
      rw [hcast]
      exact hk_gt
    exact_mod_cast hq
  omega
