import OMAStatements.S_mo_391547

open OMA.S_mo_391547

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_391547.main := by
  have hdec : ∀ x k : ℕ, decide (x = k) = (x == k) := by
    intro x k
    by_cases h : x = k
    · subst h; simp
    · simp [h, beq_iff_eq]
  intro n hn k
  have key : ∀ n : ℕ, n ≤ 7 →
      ((List.range' 1 n).permutations'.map (fun p => (peaks p).length) : Multiset ℕ) =
      ((List.range' 1 n).permutations'.map (fun p => (peaks (runsort p)).length) : Multiset ℕ) := by
    intro n hn
    interval_cases n <;> decide
  have hk := congrArg (fun m : Multiset ℕ => m.count k) (key n hn)
  have e1 : List.filter (fun p : List ℕ => decide ((peaks p).length = k)) (List.range' 1 n).permutations'
      = List.filter (fun p : List ℕ => ((peaks p).length == k)) (List.range' 1 n).permutations' := by
    apply List.filter_congr
    intro p _
    exact hdec _ _
  have e2 : List.filter (fun p : List ℕ => decide ((peaks (runsort p)).length = k)) (List.range' 1 n).permutations'
      = List.filter (fun p : List ℕ => ((peaks (runsort p)).length == k)) (List.range' 1 n).permutations' := by
    apply List.filter_congr
    intro p _
    exact hdec _ _
  simp only [Multiset.coe_count, List.count_eq_length_filter] at hk
  rw [e1, e2]
  have fm1 : (List.filter (fun x : ℕ => x == k) (List.map (fun p : List ℕ => (peaks p).length) (List.range' 1 n).permutations')).length
      = (List.filter (fun p : List ℕ => ((peaks p).length == k)) (List.range' 1 n).permutations').length := by
    rw [List.filter_map, List.length_map]
    rfl
  have fm2 : (List.filter (fun x : ℕ => x == k) (List.map (fun p : List ℕ => (peaks (runsort p)).length) (List.range' 1 n).permutations')).length
      = (List.filter (fun p : List ℕ => ((peaks (runsort p)).length == k)) (List.range' 1 n).permutations').length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [fm1, fm2] at hk
  simpa using hk
