import OMAStatements.S_mo_511509
import Mathlib

/-!
# Proof of the entrywise 1,1 versus Frobenius norm bounds (`mo-511509`)

We prove, for an `M x M` real matrix `A`:
1. the support bound `(l11 A) ^ 2 <= suppSize A * frobSq A`, obtained from Cauchy-Schwarz applied
   to the vector of absolute values of the nonzero entries;
2. its consequence the trivial bound `(l11 A) ^ 2 <= M * M * frobSq A` (as `suppSize A <= M * M`);
3. the coordinate-projection bound `(l11 (P - Q)) ^ 2 <= 2 * K * frobSq (P - Q)` for two rank-`K`
   coordinate projections, since `P - Q` is supported on the symmetric difference of the two
   supports, which has at most `2 * K` elements.
-/

namespace OMA.P_mo_511509

open Matrix OMA.S_mo_511509

lemma frobSq_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ frobSq A := by
  unfold frobSq; positivity

lemma part_a {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A := by
  have hsub : (Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  have hz1 : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin M)),
      p ∉ Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0) → |A p.1 p.2| = 0 := by
    intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    simp [hp]
  have hz2 : ∀ p ∈ (Finset.univ : Finset (Fin M × Fin M)),
      p ∉ Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0) → (A p.1 p.2) ^ 2 = 0 := by
    intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
    simp [hp]
  have h1 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0), |A p.1 p.2|)
      = l11 A := by
    rw [l11]; exact Finset.sum_subset hsub hz1
  have h2 : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0), (A p.1 p.2) ^ 2)
      = frobSq A := by
    rw [frobSq]; exact Finset.sum_subset hsub hz2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0))
    (fun p => |A p.1 p.2|) (fun _ => (1:ℝ))
  simp only [mul_one, one_pow, sq_abs] at hcs
  rw [h1, h2] at hcs
  have hone : (∑ p ∈ Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0), (1:ℝ))
      = (suppSize A : ℝ) := by
    rw [suppSize]; simp
  rw [hone] at hcs
  rw [mul_comm]
  exact hcs

lemma part_b {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (l11 A) ^ 2 ≤ ((M : ℝ) * M) * frobSq A := by
  have h := part_a A
  have hcard : (suppSize A : ℝ) ≤ (M : ℝ) * M := by
    rw [suppSize]
    have hle : (Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)).card
        ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have huniv : ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) = (M : ℝ) * M := by
      simp [Finset.card_univ, Fintype.card_prod]
    calc ((Finset.univ.filter (fun p : Fin M × Fin M => A p.1 p.2 ≠ 0)).card : ℝ)
        ≤ ((Finset.univ : Finset (Fin M × Fin M)).card : ℝ) := by exact_mod_cast hle
      _ = (M : ℝ) * M := huniv
  calc (l11 A) ^ 2 ≤ (suppSize A : ℝ) * frobSq A := h
    _ ≤ ((M : ℝ) * M) * frobSq A := mul_le_mul_of_nonneg_right hcard (frobSq_nonneg A)

lemma suppSize_coord {M : ℕ} (K : ℕ) (P Q : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsCoordProj K P) (hQ : IsCoordProj K Q) : suppSize (P - Q) ≤ 2 * K := by
  obtain ⟨S, hScard, hPS⟩ := hP
  obtain ⟨T, hTcard, hQT⟩ := hQ
  rw [suppSize]
  set sp := Finset.univ.filter (fun p : Fin M × Fin M => (P - Q) p.1 p.2 ≠ 0) with hsp
  let U : Finset (Fin M) := S ∪ T
  have hUcard : U.card ≤ 2 * K := by
    have h1 : U.card ≤ S.card + T.card := Finset.card_union_le S T
    have h2 : S.card + T.card = 2 * K := by rw [hScard, hTcard]; ring
    omega
  have key : ∀ p ∈ sp, p.1 = p.2 ∧ p.1 ∈ U := by
    intro p hp
    simp only [hsp, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : (P - Q) p.1 p.2 ≠ 0 := hp
    have hval : (P - Q) p.1 p.2
        = (if p.1 = p.2 ∧ p.1 ∈ S then (1:ℝ) else 0)
          - (if p.1 = p.2 ∧ p.1 ∈ T then (1:ℝ) else 0) := by
      rw [Matrix.sub_apply, hPS, hQT]
    have hdiag : p.1 = p.2 := by
      by_contra h
      apply hne
      rw [hval]
      simp [h]
    refine ⟨hdiag, ?_⟩
    by_cases hS : p.1 ∈ S
    · exact Finset.mem_union_left _ hS
    · by_cases hT : p.1 ∈ T
      · exact Finset.mem_union_right _ hT
      · exfalso; apply hne
        rw [hval]
        simp [hS, hT]
  have hinj : Set.InjOn (fun p : Fin M × Fin M => p.1) (↑sp : Set (Fin M × Fin M)) := by
    intro p hp q hq hpq
    have hp' := key p (by simpa using hp)
    have hq' := key q (by simpa using hq)
    have hpq' : p.1 = q.1 := hpq
    refine Prod.ext hpq' ?_
    rw [← hp'.1, hpq', hq'.1]
  have hcard1 : (sp.image (fun p : Fin M × Fin M => p.1)).card = sp.card :=
    Finset.card_image_of_injOn hinj
  have hsubU : sp.image (fun p : Fin M × Fin M => p.1) ⊆ U := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    rw [← hpx]
    exact (key p hp).2
  calc sp.card = (sp.image (fun p : Fin M × Fin M => p.1)).card := hcard1.symm
    _ ≤ U.card := Finset.card_le_card hsubU
    _ ≤ 2 * K := hUcard

lemma part_c {M : ℕ} (K : ℕ) (P Q : Matrix (Fin M) (Fin M) ℝ)
    (hP : IsCoordProj K P) (hQ : IsCoordProj K Q) :
    (l11 (P - Q)) ^ 2 ≤ (2 * (K : ℝ)) * frobSq (P - Q) := by
  have h := part_a (P - Q)
  have hs := suppSize_coord K P Q hP hQ
  calc (l11 (P - Q)) ^ 2 ≤ (suppSize (P - Q) : ℝ) * frobSq (P - Q) := h
    _ ≤ (2 * (K : ℝ)) * frobSq (P - Q) := by
      apply mul_le_mul_of_nonneg_right _ (frobSq_nonneg (P - Q))
      exact_mod_cast hs

end OMA.P_mo_511509

open Matrix OMA.S_mo_511509 OMA.P_mo_511509 in
theorem OMA.solution : type_of% @OMA.S_mo_511509.main := by
  intro M
  exact ⟨fun A => part_a A, fun A => part_b A, fun K P Q hP hQ => part_c K P Q hP hQ⟩
