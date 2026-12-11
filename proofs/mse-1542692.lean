import OMAStatements.S_mse_1542692

open Finset Filter Topology

theorem OMA.solution : type_of% @OMA.S_mse_1542692.main := by
  constructor
  · intro n
    induction n with
    | zero => simp [OMA.S_mse_1542692.area]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold OMA.S_mse_1542692.area
      push_cast
      field_simp
      ring
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by
      unfold OMA.S_mse_1542692.area; positivity)]
    have h : ∀ n : ℕ, (∑ i ∈ Finset.range n, OMA.S_mse_1542692.area i) = 1 - 1/((n:ℝ)+1) := by
      intro n
      induction n with
      | zero => simp [OMA.S_mse_1542692.area]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        unfold OMA.S_mse_1542692.area
        push_cast
        field_simp
        ring
    simp_rw [h]
    have ht : Tendsto (fun n : ℕ => (1:ℝ) - 1/((n:ℝ)+1)) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ht
