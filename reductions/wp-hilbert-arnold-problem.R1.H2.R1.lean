import OMAReductions.R_wp_hilbert_arnold_problem_R1

-- Credit: @chenran818
namespace OMA.R_wp_hilbert_arnold_problem_R1_H2_R1
open Set TopologicalSpace OMA.S_wp_hilbert_arnold_problem

/-- Every periodic orbit support is connected (continuity of its curve). -/
private theorem period_preconnected {v : Point → Point} {C : Set Point}
    (hc : IsPeriodicOrbit v C) : IsPreconnected C := by
  obtain ⟨γ,T,hT,hper,hneq,rfl,hderiv⟩ := hc
  exact isPreconnected_range (continuous_iff_continuousAt.mpr fun t =>
    (hderiv t).2.continuousAt)

/-- A disconnected compact set has a Vietoris open neighborhood consisting
only of disconnected sets. Thus no smooth dynamics input is needed there. -/
private theorem separated_support (K : NonemptyCompacts Point)
    (hk : ¬ IsPreconnected (K : Set Point)) :
    ∃ S : Set (NonemptyCompacts Point), IsOpen S ∧ K ∈ S ∧
      ∀ D ∈ S, ¬ IsPreconnected (D : Set Point) := by
  rw [isPreconnected_closed_iff] at hk
  push Not at hk
  obtain ⟨s,t,hs,ht,hcover,hsne,htne,hno⟩ := hk
  have hc : IsClosed (K : Set Point) := K.isCompact.isClosed
  have hdis : Disjoint ((K : Set Point) ∩ s) ((K : Set Point) ∩ t) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx,hxs⟩ ⟨_,hxt⟩
    have hm : x ∈ (K : Set Point) ∩ (s ∩ t) := ⟨hx,hxs,hxt⟩
    rw [hno] at hm
    exact hm
  obtain ⟨u,v,hu,hv,hsu,htv,huv⟩ :=
    normal_separation (hc.inter hs) (hc.inter ht) hdis
  let S₁ : Set (NonemptyCompacts Point) := {D | (D : Set Point) ⊆ u ∪ v}
  let S₂ : Set (NonemptyCompacts Point) := {D | ((D : Set Point) ∩ u).Nonempty}
  let S₃ : Set (NonemptyCompacts Point) := {D | ((D : Set Point) ∩ v).Nonempty}
  refine ⟨S₁ ∩ S₂ ∩ S₃, ?_, ?_, ?_⟩
  · exact ((NonemptyCompacts.isOpen_subsets_of_isOpen (hu.union hv)).inter
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hu)).inter
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hv)
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro x hx
      rcases hcover hx with hx' | hx'
      · exact Or.inl (hsu ⟨hx,hx'⟩)
      · exact Or.inr (htv ⟨hx,hx'⟩)
    · obtain ⟨x,hx,hxs⟩ := hsne
      exact ⟨x,hx,hsu ⟨hx,hxs⟩⟩
    · obtain ⟨x,hx,hxt⟩ := htne
      exact ⟨x,hx,htv ⟨hx,hxt⟩⟩
  · rintro D ⟨⟨hduv,hdu⟩,hdv⟩ hcon
    change (D : Set Point) ⊆ u ∪ v at hduv
    change ((D : Set Point) ∩ u).Nonempty at hdu
    change ((D : Set Point) ∩ v).Nonempty at hdv
    obtain ⟨x,hxd,hxu⟩ := hdu
    obtain ⟨y,hyd,hyv⟩ := hdv
    rcases hcon.subset_or_subset hu hv huv hduv with hu' | hv'
    · exact Set.disjoint_left.mp huv (hu' hyd) hyv
    · exact Set.disjoint_left.mp huv hxu (hv' hxd)

private theorem no_cycles_near_disconnected {n : ℕ} {U : Set (Parameters n)}
    (B : Set (Parameters n)) (F : Family n U) (a : Parameters n)
    (K : NonemptyCompacts Point) (hk : ¬ IsPreconnected (K : Set Point)) :
    ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
      IsOpen V ∧ (a,K) ∈ V ∧
      ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b,x)) C ∧
        ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b,D) ∈ V}.encard ≤ N := by
  obtain ⟨S,hS,hKS,hdisc⟩ := separated_support K hk
  refine ⟨univ ×ˢ S,0,isOpen_univ.prod hS,⟨mem_univ _,hKS⟩,?_⟩
  intro b hb
  have hempty : {C : Set Point | IsLimitCycle (fun x => F.field (b,x)) C ∧
        ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b,D) ∈ univ ×ˢ S} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro C ⟨hc,D,hDC,hD⟩
    exact hdisc D hD.2 (hDC ▸ period_preconnected hc.1)
  rw [hempty,Set.encard_empty]
  simp

/-- Singleton support: uniform cyclicity of an isolated shrinking orbit
at a generic parameter-dependent singular point. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          (K : Set Point).Subsingleton →
          (∃ x ∈ (K : Set Point), F.field (a,x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a,K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b,x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b,D) ∈ V}.encard ≤ N

/-- Nontrivial connected equilibrium-containing support:
the polycycle and other possible non-singleton accumulation supports. -/
def H2 : Prop :=
  ∀ (n : ℕ) (U B : Set (Parameters n)), IsOpen U → IsCompact B → B ⊆ U →
    letI := smoothTopology n U
    ∃ O : ℕ → Set (Family n U), (∀ i, IsOpen (O i) ∧ Dense (O i)) ∧
      ∀ F : Family n U, (∀ i, F ∈ O i) →
        ∀ a ∈ B, ∀ K : NonemptyCompacts Point,
          (K : Set Point) ⊆ Metric.sphere 0 1 →
          IsPreconnected (K : Set Point) → ¬ (K : Set Point).Subsingleton →
          (∃ x ∈ (K : Set Point), F.field (a,x) = 0) →
          ∃ (V : Set (Parameters n × NonemptyCompacts Point)) (N : ℕ),
            IsOpen V ∧ (a,K) ∈ V ∧
            ∀ b ∈ B, {C : Set Point | IsLimitCycle (fun x => F.field (b,x)) C ∧
              ∃ D : NonemptyCompacts Point, (D : Set Point) = C ∧ (b,D) ∈ V}.encard ≤ N

theorem main : H1 → H2 → OMA.R_wp_hilbert_arnold_problem_R1.H2 := by
  intro h₁ h₂ n U B hU hB hBU
  letI := smoothTopology n U
  obtain ⟨O₁,hO₁,hF₁⟩ := h₁ n U B hU hB hBU
  obtain ⟨O₂,hO₂,hF₂⟩ := h₂ n U B hU hB hBU
  refine ⟨fun i => O₁ i ∩ O₂ i, fun i => ⟨(hO₁ i).1.inter (hO₂ i).1,
    (hO₁ i).2.inter_of_isOpen_left (hO₂ i).2 (hO₁ i).1⟩, ?_⟩
  intro F hF a ha K hKS hzero
  by_cases hs : (K : Set Point).Subsingleton
  · exact hF₁ F (fun i => (hF i).1) a ha K hKS hs hzero
  by_cases hc : IsPreconnected (K : Set Point)
  · exact hF₂ F (fun i => (hF i).2) a ha K hKS hc hs hzero
  · exact no_cycles_near_disconnected B F a K hc

end OMA.R_wp_hilbert_arnold_problem_R1_H2_R1
