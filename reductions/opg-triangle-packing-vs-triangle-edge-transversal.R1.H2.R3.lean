import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1

-- Credit: @chenran818
namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R3
open SimpleGraph Finset

/-- Peeling one triangle with a private edge reduces the packing cap by one.
The other two edges suffice to restore a cover. -/
private theorem peel {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k)
    (hP : ∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k)
    (t : Finset V) (ht : G.IsNClique 3 t)
    (a b : V) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b)
    (huniq : ∀ s : Finset V, G.IsNClique 3 s → a ∈ s → b ∈ s → s = t)
    (ih : ∀ H : SimpleGraph V,
      (∀ T : Finset (Finset V), (∀ t ∈ T, H.IsNClique 3 t) →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k-1) →
      ∃ S : Finset (Sym2 V), S.card ≤ 2*(k-1) ∧
        (H.deleteEdges (S : Set (Sym2 V))).CliqueFree 3) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  classical
  have hc' : ∃ c ∈ t, c ≠ a ∧ c ≠ b := by
    by_contra! h
    have hsub : t ⊆ {a,b} := by
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · have hxb := h x hx hxa
        simp [hxb]
    have hcard := Finset.card_le_card hsub
    rw [ht.card_eq,Finset.card_pair hab] at hcard
    omega
  obtain ⟨c,hc,hca,hcb⟩ := hc'
  have ht_eq : t = {a,b,c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    · rw [ht.card_eq]
      simp [hab,hca.symm,hcb.symm]
  let R : Finset (Sym2 V) := {s(a,b),s(a,c),s(b,c)}
  let A : Finset (Sym2 V) := {s(a,c),s(b,c)}
  let H := G.deleteEdges (R : Set (Sym2 V))
  have hdis (u : Finset V) (hu : H.IsNClique 3 u) : (t ∩ u).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxt,hxu⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyt,hyu⟩ := Finset.mem_inter.mp hy
    by_contra hxy
    have hAdj : H.Adj x y := hu.isClique hxu hyu hxy
    have hnR := (SimpleGraph.deleteEdges_adj.mp hAdj).2
    apply hnR
    change s(x,y) ∈ R
    rw [ht_eq] at hxt hyt
    simp only [Finset.mem_insert,Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl | rfl | rfl <;>
      rcases hyt with rfl | rfl | rfl <;>
      (try contradiction) <;> simp [R,Sym2.eq_iff]
  have hPH : ∀ P : Finset (Finset V), (∀ u ∈ P, H.IsNClique 3 u) →
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → (u ∩ v).card ≤ 1) → P.card ≤ k-1 := by
    intro P hPc hPd
    have htP : t ∉ P := by
      intro h
      have hbad := hdis t (hPc t h)
      rw [Finset.inter_self,ht.card_eq] at hbad
      omega
    have h := hP (insert t P) (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ht
      · exact (hPc u hu).mono (SimpleGraph.deleteEdges_le _)) (by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hut | huP
      · rcases Finset.mem_insert.mp hv with hvt | hvP
        · exact (huv (hut.trans hvt.symm)).elim
        · subst u
          exact hdis v (hPc v hvP)
      · rcases Finset.mem_insert.mp hv with hvt | hvP
        · subst v
          rw [Finset.inter_comm]
          exact hdis u (hPc u huP)
        · exact hPd u huP v hvP huv)
    rw [Finset.card_insert_of_notMem htP] at h
    omega
  obtain ⟨S,hS,hfree⟩ := ih H hPH
  refine ⟨S ∪ A,?_,?_⟩
  · have hAc : A.card ≤ 2 := by
      dsimp [A]
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le S A).trans (by omega)
  · intro u hu
    have huG : G.IsNClique 3 u := hu.mono (SimpleGraph.deleteEdges_le _)
    have hnotA (x y : V) (hx : x ∈ u) (hy : y ∈ u) (hne : x ≠ y) :
        s(x,y) ∉ A := by
      intro h
      exact (SimpleGraph.deleteEdges_adj.mp (hu.isClique hx hy hne)).2 (by
        exact Finset.mem_union.mpr (Or.inr h))
    have hunet : u ≠ t := by
      intro h
      apply hnotA a c (h.symm ▸ ha) (h.symm ▸ hc) hca.symm
      simp [A]
    apply hfree u
    refine ⟨?_,hu.card_eq⟩
    intro x hx y hy hxy
    have hxU : x ∈ u := hx
    have hyU : y ∈ u := hy
    have hGxy := SimpleGraph.deleteEdges_adj.mp (hu.isClique hx hy hxy)
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨SimpleGraph.deleteEdges_adj.mpr ⟨hGxy.1,?_⟩,?_⟩
    · intro hR
      change s(x,y) ∈ R at hR
      simp only [R,Finset.mem_insert,Finset.mem_singleton] at hR
      rcases hR with he | he | he
      · have hxy' := Sym2.eq_iff.mp he
        rcases hxy' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hunet (huniq u huG hxU hyU)
        · exact hunet (huniq u huG hyU hxU)
      · apply hnotA x y hxU hyU hxy
        simp [A,he]
      · apply hnotA x y hxU hyU hxy
        simp [A,he]
    · intro h
      exact hGxy.2 (Finset.mem_union.mpr (Or.inl h))

/-- The open part after local peeling: every edge of every triangle occurs
in at least one other triangle. Edges outside all triangles are irrelevant. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    (∀ t : Finset V, G.IsNClique 3 t → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      ∃ s : Finset V, G.IsNClique 3 s ∧ s ≠ t ∧ a ∈ s ∧ b ∈ s) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- Classical small packing caps for terminating the peeling induction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), k ≤ 1 →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    (∀ t : Finset V, G.IsNClique 3 t → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      ∃ s : Finset V, G.IsNClique 3 s ∧ s ≠ t ∧ a ∈ s ∧ b ∈ s) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 →
    OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1.H2 := by
  intro hcore hbase V _ _ G k hk hP
  classical
  revert G hP
  clear hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro G hP
    by_cases h : ∀ t : Finset V, G.IsNClique 3 t → ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
        ∃ s : Finset V, G.IsNClique 3 s ∧ s ≠ t ∧ a ∈ s ∧ b ∈ s
    · by_cases hk : k ≤ 1
      · exact hbase V G k hk hP h
      · exact hcore V G k (by omega) hP h
    push Not at h
    obtain ⟨t,ht,a,ha,b,hb,hab,huniq⟩ := h
    have hk : 0 < k := by
      have h1 := hP {t} (by simpa using ht) (by simp)
      simp at h1
      omega
    apply peel G hk hP t ht a b ha hb hab
      (fun s hs hsa hsb => by
        by_contra hst
        exact huniq s hs hst hsa hsb)
    exact ih (k-1) (by omega)

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R3
