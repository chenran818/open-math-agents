import OMAReductions.R_mo_373083_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_373083_R1.H2 := by
  classical
  intro n s t hst a b
  have hsub : s ⊆ t := hst
  have hcard : (t \ s).card = t.card - s.card := Finset.card_sdiff_of_subset hsub
  rw [← hcard, add_pow]
  let I := Finset.univ.filter (fun z : Finset (Fin n) => s ≤ z ∧ z ≤ t)
  have hbij : ∑ z ∈ I, a ^ (z.card - s.card) * b ^ (t.card - z.card) =
      ∑ u ∈ (t \ s).powerset, a ^ u.card * b ^ ((t \ s).card - u.card) := by
    refine Finset.sum_bij (fun z _ => z \ s) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_powerset]
      have hz' := (Finset.mem_filter.mp hz).2
      exact Finset.sdiff_subset_sdiff hz'.2 (Finset.Subset.refl s)
    · intro z1 hz1 z2 hz2 heq
      have h1 := (Finset.mem_filter.mp hz1).2.1
      have h2 := (Finset.mem_filter.mp hz2).2.1
      calc z1 = (z1 \ s) ∪ s := (Finset.sdiff_union_of_subset h1).symm
        _ = (z2 \ s) ∪ s := by rw [heq]
        _ = z2 := Finset.sdiff_union_of_subset h2
    · intro u hu
      have hut : u ⊆ t \ s := Finset.mem_powerset.mp hu
      have hdisj : Disjoint u s := Disjoint.mono_left hut disjoint_sdiff_self_left
      refine ⟨u ∪ s, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.subset_union_right, Finset.union_subset ?_ hsub⟩
        exact hut.trans Finset.sdiff_subset
      · exact Finset.union_sdiff_cancel_right hdisj
    · intro z hz
      have h1 : s ⊆ z := (Finset.mem_filter.mp hz).2.1
      have h2 : z ⊆ t := (Finset.mem_filter.mp hz).2.2
      have hc1 : (z \ s).card = z.card - s.card := Finset.card_sdiff_of_subset h1
      have hle1 : s.card ≤ z.card := Finset.card_le_card h1
      have hle2 : z.card ≤ t.card := Finset.card_le_card h2
      rw [hc1, hcard]
      congr 2
      omega
  rw [hbij]
  have hpow : ∑ u ∈ (t \ s).powerset, a ^ u.card * b ^ ((t \ s).card - u.card) =
      ∑ k ∈ Finset.range ((t \ s).card + 1),
        ∑ u ∈ (t \ s).powersetCard k, a ^ k * b ^ ((t \ s).card - k) := by
    rw [Finset.sum_powerset]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro u hu
    rw [(Finset.mem_powersetCard.mp hu).2]
  rw [hpow]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring
