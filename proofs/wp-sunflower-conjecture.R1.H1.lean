import OMAReductions.R_wp_sunflower_conjecture_R1

-- uses note #956612
open Finset

theorem OMA.solution : OMA.R_wp_sunflower_conjecture_R1.H1 := by
  classical
  intro covered r hr
  obtain ⟨C,hC⟩ := covered r hr
  refine ⟨max C r, ?_⟩
  intro k n F uniform size
  by_cases hk0 : k = 0
  · subst k
    have hsub : F ⊆ {∅} := by
      intro A hA
      simp [Finset.card_eq_zero.mp (uniform A hA)]
    have h := card_le_card hsub
    simp at h size
    omega
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨G,hGF,hG⟩ := exists_subset_card_eq (s:=F) (n:=r) (by
      rw [pow_one] at size
      exact (le_max_right C r).trans size.le)
    refine ⟨G,hGF,hG,∅,?_⟩
    intro A hA B hB hne
    obtain ⟨a,rfl⟩ := card_eq_one.mp (uniform A (hGF hA))
    obtain ⟨b,rfl⟩ := card_eq_one.mp (uniform B (hGF hB))
    have hab : a ≠ b := by
      intro h
      exact hne (congrArg (fun x => ({x} : Finset (Fin n))) h)
    ext x
    simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
    exact fun ⟨ha,hb⟩ => hab (ha.symm.trans hb)
  let S := F.biUnion id
  have hsub (A : Finset (Fin n)) (hA : A ∈ F) : A ⊆ S := by
    intro x hx
    exact mem_biUnion.mpr ⟨A,hA,hx⟩
  have hSpos : 1 ≤ S.card := by
    obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0 < F.card)
    have h := card_le_card (hsub A hA)
    rw [uniform A hA] at h
    omega
  let e0 : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let e : Fin S.card ↪ Fin n := e0.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let E : Finset (Fin S.card) ↪ Finset (Fin n) := ⟨Finset.map e, Finset.map_injective e⟩
  let comp (A : Finset (Fin n)) : Finset (Fin S.card) :=
    univ.filter fun x => e x ∈ A
  have range_e (x : Fin n) (hx : x ∈ S) : ∃ t, e t = x :=
    ⟨e0 ⟨x,hx⟩, by simp [e]⟩
  have hback (A : Finset (Fin n)) (hA : A ∈ F) : (comp A).map e = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ht).2
    · intro hx
      obtain ⟨t,rfl⟩ := range_e x (hsub A hA hx)
      exact mem_map.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  let Fc := F.image comp
  have hFc : Fc.map E = F := by
    ext A
    constructor
    · rintro hA
      obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hB
      change (comp D).map e ∈ F
      rwa [hback D hD]
    · intro hA
      exact mem_map.mpr ⟨comp A,mem_image.mpr ⟨A,hA,rfl⟩,hback A hA⟩
  have hcard : Fc.card = F.card := by rw [← hFc,card_map]
  have huni : ∀ A ∈ Fc, A.card = k := by
    intro A hA
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hA
    rw [← card_map e,hback D hD,uniform D hD]
  have hunion : Fc.biUnion id = univ := by
    apply eq_univ_of_forall
    intro t
    have ht : e t ∈ S := (e0.symm t).property
    obtain ⟨D,hD,hDt⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨comp D,mem_image.mpr ⟨D,hD,rfl⟩,mem_filter.mpr ⟨mem_univ _,hDt⟩⟩
  have hsize : C^k < Fc.card := by
    rw [hcard]
    exact (Nat.pow_le_pow_left (le_max_left C r) k).trans_lt size
  obtain ⟨G,hGF,hGc,Y,hY⟩ := hC k S.card (by omega) hSpos Fc huni hunion hsize
  refine ⟨G.map E, ?_, by simpa using hGc, Y.map e, ?_⟩
  · intro A hA
    rw [← hFc]
    obtain ⟨B,hB,rfl⟩ := mem_map.mp hA
    exact mem_map.mpr ⟨B,hGF hB,rfl⟩
  · intro A hA B hB hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hB
    have hab : a ≠ b := fun h => hne (congrArg E h)
    change a.map e ∩ b.map e = Y.map e
    rw [← map_inter, hY a ha b hb hab]
