import OMAReductions.R_opg_kneser_poulsen_conjecture_R1
import Mathlib

-- Reduction opg-kneser-poulsen-conjecture.R1.H2.R1 of step opg-kneser-poulsen-conjecture.R1.H2
-- Credit: @chenran818

namespace OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1

/-! Arman, Bondarenko, Prymak and Radchenko, arXiv:2611.41086v1 (30 November 2026), Theorems 1.1 and 1.3, give the two mathematical subcases H1 and H2 (unit-radius specialization). The all-center conjecture remains open. We eliminate duplicates, separate disconnected expanded overlap components, approximate weak by strict expansions via continuity from above, and translate and bound both configurations using the connected cut condition. Only the strictly expanding, bounded, connected, non-cospherical case with at least d+6 centers remains. Credit @kaitsbox37-pixel for the parent dimension split. -/

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

private lemma union_reindex {n m : ℕ} (T : Finset (Fin m)) (p : Fin m→EuclideanSpace ℝ (Fin n)) :
    (⋃ i : Fin T.card, closedBall (p (T.orderEmbOfFin rfl i)) 1) =
      ⋃ i ∈ T, closedBall (p i) 1 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨T.orderEmbOfFin rfl i,Finset.orderEmbOfFin_mem T rfl i,hi⟩
  · rintro ⟨i,hi,hx⟩
    have h : i∈Set.range (T.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hi
    obtain ⟨j,rfl⟩ := h
    exact ⟨j,hx⟩

private lemma split_union {n m : ℕ} (T : Finset (Fin m)) (p : Fin m→EuclideanSpace ℝ (Fin n)) :
    (⋃ i, closedBall (p i) 1) =
      (⋃ i∈T, closedBall (p i) 1) ∪ (⋃ i∈(Finset.univ\T), closedBall (p i) 1) := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hx⟩
    by_cases h : i∈T
    · exact Or.inl ⟨i,h,hx⟩
    · exact Or.inr ⟨i,h,hx⟩
  · rintro (⟨i,_,hx⟩|⟨i,_,hx⟩) <;> exact ⟨i,hx⟩

private lemma disjoint_q_cut {n m : ℕ} (T : Finset (Fin m)) (q : Fin m→EuclideanSpace ℝ (Fin n))
    (hcut : ∀ i∈T,∀ j∉T,2<dist (q i) (q j)) :
    Disjoint (⋃ i∈T, closedBall (q i) 1) (⋃ i∈(Finset.univ\T), closedBall (q i) 1) := by
  rw [Set.disjoint_left]
  intro x hx hy
  simp only [Set.mem_iUnion,Metric.mem_closedBall,Finset.mem_sdiff,Finset.mem_univ,true_and] at hx hy
  obtain ⟨i,hi,hxi⟩ := hx
  obtain ⟨j,hj,hxj⟩ := hy
  have h := hcut i hi j hj
  have htri := dist_triangle (q i) x (q j)
  rw [dist_comm (q i) x] at htri
  linarith

private lemma translate_union_volume {n m : ℕ} (p : Fin m→EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) :
    volume (⋃ i, closedBall (p i-a) 1) = volume (⋃ i, closedBall (p i) 1) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, closedBall (p i) 1
  have he : (⋃ i, closedBall (p i-a) 1) = (-a) +ᵥ U := by
    ext x
    simp only [Set.mem_iUnion,Metric.mem_closedBall,Set.mem_vadd_set]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨x+a,?_,by simp⟩
      exact Set.mem_iUnion.mpr ⟨i,by rw [mem_closedBall,dist_eq_norm,show x+a-p i=x-(p i-a) by abel]; simpa [dist_eq_norm] using hi⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      refine ⟨i,?_⟩
      change dist (-a+y) (p i-a) ≤ 1
      rw [dist_eq_norm,show -a+y-(p i-a)=y-p i by abel]
      simpa [mem_closedBall,dist_eq_norm] using hi
  rw [he,measure_vadd]

private lemma connected_bound {n m : ℕ} (q : Fin m→EuclideanSpace ℝ (Fin n))
    (hconn : ∀ T : Finset (Fin m), T.Nonempty → T ≠ Finset.univ →
      ∃ i∈T,∃ j∉T,dist (q i) (q j)≤2) (j0 i : Fin m) :
    dist (q i) (q j0) ≤ 2*(m:ℝ) := by
  classical
  let T (k:ℕ) := Finset.univ.filter (fun j : Fin m => dist (q j) (q j0)≤2*(k:ℝ))
  have hmem : ∀ k,j0∈T k := by intro k; simp [T]
  have hmono : ∀ k, T k⊆T (k+1) := by
    intro k j hj
    have h := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    push_cast
    linarith
  have hcard : ∀ k,min (k+1) m≤(T k).card := by
    intro k
    induction k with
    | zero =>
      have h := Finset.card_pos.mpr ⟨j0,hmem 0⟩
      omega
    | succ k ih =>
      by_cases he : T k=Finset.univ
      · have hsub := hmono k
        rw [he] at hsub
        have h' := Finset.card_le_card hsub
        simp only [Finset.card_univ,Fintype.card_fin] at h'
        omega
      · obtain ⟨u,hu,v,hv,hd⟩ := hconn (T k) ⟨j0,hmem k⟩ he
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' : v∈T (k+1) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          have htri := dist_triangle (q v) (q u) (q j0)
          rw [dist_comm (q v) (q u)] at htri
          push_cast
          linarith
        have hs : T k⊂T (k+1) := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨hmono k,?_⟩
          intro heq
          exact hv (heq.symm ▸ hv')
        have hl := Finset.card_lt_card hs
        have hle : (T k).card ≤ m := by simpa using Finset.card_le_univ (T k)
        omega
  have hM := hcard m
  have hM' : m≤(T m).card := by omega
  have he : T m=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa
  have hi : i∈T m := by rw [he]; simp
  exact (Finset.mem_filter.mp hi).2

set_option maxHeartbeats 2000000 in
private lemma weak_from_strict {n m : ℕ} (hm : 0 < m)
    (p q : Fin m→EuclideanSpace ℝ (Fin n)) (hq : Function.Injective q)
    (hexp : ∀ i j, dist (p i) (p j)≤dist (q i) (q j))
    (hstrict : ∀ r : Fin m→EuclideanSpace ℝ (Fin n),
      (∀ i j,i≠j → dist (p i) (p j)<dist (r i) (r j)) →
      volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (r i) 1)) :
    volume (⋃ i, closedBall (p i) 1) ≤ volume (⋃ i, closedBall (q i) 1) := by
  classical
  let U (j:ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i, closedBall (q i) (1+1/((j:ℝ)+1))
  let M : ℝ := 1+∑ i,‖q i‖
  have hM : 0<M := by dsimp [M]; positivity
  have hbound : ∀ i,‖q i‖≤ M := by
    intro i
    have h : ‖q i‖≤∑ j,‖q j‖ := Finset.single_le_sum (fun j hj => norm_nonneg _) (Finset.mem_univ i)
    dsimp [M]
    linarith
  have hu : ∀ j, volume (⋃ i, closedBall (p i) 1)≤volume (U j) := by
    intro j
    let δ : ℝ := 1/(((j:ℝ)+1)*M)
    let scale : ℝ := 1+δ
    let r (i:Fin m) := scale • q i
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hscale : 1<scale := by dsimp [scale]; linarith
    have hs : ∀ i j,i≠j → dist (p i) (p j)<dist (r i) (r j) := by
      intro i j hij
      have hd : 0<dist (q i) (q j) := dist_pos.mpr (fun h => hij (hq h))
      dsimp [r]
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (by linarith)]
      exact (hexp i j).trans_lt (by nlinarith [mul_pos (sub_pos.mpr hscale) hd])
    refine (hstrict r hs).trans (measure_mono ?_)
    intro x hx
    obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp hx
    have hshift : dist (r i) (q i)=δ*‖q i‖ := by
      dsimp [r,scale]
      rw [dist_eq_norm,add_smul,one_smul,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hd : δ*‖q i‖≤1/((j:ℝ)+1) := by
      calc
        δ*‖q i‖≤δ*M := mul_le_mul_of_nonneg_left (hbound i) hδ.le
        _ = _ := by dsimp [δ]; field_simp
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    have htri := dist_triangle x (r i) (q i)
    rw [hshift] at htri
    exact Metric.mem_closedBall.mpr (by have := Metric.mem_closedBall.mp hxi; linarith)
  have hanti : Antitone U := by
    intro j k hjk x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    have hrad : (1:ℝ)/((k:ℝ)+1)≤1/((j:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    exact Metric.mem_closedBall.mpr (by have := Metric.mem_closedBall.mp hi; linarith)
  have hmeas : ∀ j,MeasurableSet (U j) := fun j => MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet)
  have hcomp : IsCompact (U 0) := isCompact_iUnion (fun i => isCompact_closedBall (q i) _)
  have hfin : volume (U 0)≠∞ := (hcomp.measure_lt_top (μ:=volume)).ne
  have hInter : (⋂ j,U j)=(⋃ i,closedBall (q i) 1) := by
    ext x
    constructor
    · intro hx
      by_contra! hn
      simp only [Set.mem_iUnion,Metric.mem_closedBall,not_exists,not_le] at hn
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image (Finset.univ:Finset (Fin m))
        (fun i => dist x (q i)) ⟨⟨0,hm⟩,Finset.mem_univ _⟩
      let ε := dist x (q i)-1
      have hε : 0<ε := by dsimp [ε]; linarith [hn i]
      obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
      have hh : 1/((j:ℝ)+1)<ε := by
        apply (div_lt_iff₀ (by positivity)).mpr
        have hj' := (div_lt_iff₀ hε).mp hj
        nlinarith
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx j)
      have hv' := Metric.mem_closedBall.mp hv
      have hii := hi v (Finset.mem_univ v)
      dsimp [ε] at hh
      linarith
    · intro hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      apply Set.mem_iInter.mpr
      intro j
      exact Set.mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr (by
        have h := Metric.mem_closedBall.mp hi
        have hh : 0≤(1:ℝ)/((j:ℝ)+1) := by positivity
        linarith)⟩
  calc
    _ ≤ ⨅j,volume (U j) := le_iInf hu
    _ = volume (⋂ j,U j) := (hanti.measure_iInter (fun j => (hmeas j).nullMeasurableSet) ⟨0,hfin⟩).symm
    _ = _ := by rw [hInter]

private lemma erase_duplicate_union {n m : ℕ} (p : Fin m→EuclideanSpace ℝ (Fin n))
    (i j : Fin m) (hij : i≠j) (he : p i=p j) :
    (⋃ k,closedBall (p k) 1)=⋃ k∈(Finset.univ.erase j),closedBall (p k) 1 := by
  ext x
  simp only [Set.mem_iUnion,Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · rintro ⟨k,hk⟩
    by_cases h : k=j
    · subst k
      exact ⟨i,hij,by rwa [he]⟩
    · exact ⟨k,h,hk⟩
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩

/-- The d+5-ball theorem, Arman–Bondarenko–Prymak–Radchenko Theorem 1.1. -/
def H1 : Prop := ∀ (n m : ℕ), 3≤ n → m≤ n+5 →
    ∀ p q : Fin m→EuclideanSpace ℝ (Fin n),
      (∀ i j,dist (p i) (p j)≤dist (q i) (q j)) →
      volume (⋃ i,closedBall (p i) 1)≤volume (⋃ i,closedBall (q i) 1)

/-- Cospherical intermediate, their Theorem 1.3 specialized to unit balls. -/
def H2 : Prop := ∀ (n m : ℕ), 3≤ n →
    ∀ p q : Fin m→EuclideanSpace ℝ (Fin n),
      (∃ w : Fin m→EuclideanSpace ℝ (Fin m), (∀ i,‖w i‖=1) ∧
        ∀ i j,dist (p i) (p j)≤dist (w i) (w j) ∧ dist (w i) (w j)≤dist (q i) (q j)) →
      volume (⋃ i,closedBall (p i) 1)≤volume (⋃ i,closedBall (q i) 1)

/-- The residual compact connected strict-expansion case, with no intermediate unit-sphere configuration. -/
def H3 : Prop := ∀ (n m : ℕ), 3≤ n → n+6≤ m →
    ∀ p q : Fin m→EuclideanSpace ℝ (Fin n),
    (∃ j, p j=0 ∧ q j=0) →
    (∀ i,‖p i‖≤2*(m:ℝ) ∧ ‖q i‖≤2*(m:ℝ)) →
    (∀ i j,i≠j → dist (p i) (p j)<dist (q i) (q j)) →
    (∀ T : Finset (Fin m), T.Nonempty → T≠Finset.univ →
      ∃ i∈T,∃ j∉T,dist (q i) (q j)≤2) →
    (¬∃ w : Fin m→EuclideanSpace ℝ (Fin m), (∀ i,‖w i‖=1) ∧
      ∀ i j,dist (p i) (p j)≤dist (w i) (w j) ∧ dist (w i) (w j)≤dist (q i) (q j)) →
    volume (⋃ i,closedBall (p i) 1)≤volume (⋃ i,closedBall (q i) 1)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_opg_kneser_poulsen_conjecture_R1.H2 := by
  classical
  intro h1 h2 h3
  unfold OMA.R_opg_kneser_poulsen_conjecture_R1.H2
  intro n m hn hm
  clear hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro p q hexp
    by_cases hsmall : m≤ n+5
    · exact h1 n m hn hsmall p q hexp
    have hlarge : n+6≤ m := by omega
    by_cases hqi : Function.Injective q
    · apply weak_from_strict (by omega : 0 < m) p q hqi hexp
      intro r hs
      have hex : ∀ i j,dist (p i) (p j)≤dist (r i) (r j) := by
        intro i j
        by_cases h : i=j
        · simp [h]
        · exact (hs i j h).le
      by_cases hmid : ∃ w : Fin m→EuclideanSpace ℝ (Fin m), (∀ i,‖w i‖=1) ∧
          ∀ i j,dist (p i) (p j)≤dist (w i) (w j) ∧ dist (w i) (w j)≤dist (r i) (r j)
      · exact h2 n m hn p r hmid
      by_cases hconn : ∀ T : Finset (Fin m), T.Nonempty → T≠Finset.univ →
          ∃ i∈T,∃ j∉T,dist (r i) (r j)≤2
      · let j0 : Fin m := ⟨0,by omega⟩
        let p0 (i:Fin m) := p i-p j0
        let r0 (i:Fin m) := r i-r j0
        have hpdist : ∀ i j,dist (p0 i) (p0 j)=dist (p i) (p j) := by
          intro i j
          rw [dist_eq_norm,dist_eq_norm]
          congr 1
          dsimp [p0]
          abel
        have hrdist : ∀ i j,dist (r0 i) (r0 j)=dist (r i) (r j) := by
          intro i j
          rw [dist_eq_norm,dist_eq_norm]
          congr 1
          dsimp [r0]
          abel
        have hbound : ∀ i,‖p0 i‖≤2*(m:ℝ) ∧ ‖r0 i‖≤2*(m:ℝ) := by
          intro i
          have hr := connected_bound r hconn j0 i
          exact ⟨(hex i j0).trans hr,hr⟩
        have hconn0 : ∀ T : Finset (Fin m), T.Nonempty → T≠Finset.univ →
            ∃ i∈T,∃ j∉T,dist (r0 i) (r0 j)≤2 := by
          intro T hT hTu
          obtain ⟨i,hi,j,hj,hd⟩ := hconn T hT hTu
          exact ⟨i,hi,j,hj,by rw [hrdist]; exact hd⟩
        have hmid0 : ¬∃ w : Fin m→EuclideanSpace ℝ (Fin m), (∀ i,‖w i‖=1) ∧
            ∀ i j,dist (p0 i) (p0 j)≤dist (w i) (w j) ∧ dist (w i) (w j)≤dist (r0 i) (r0 j) := by
          rintro ⟨w,hw,hw'⟩
          apply hmid
          exact ⟨w,hw,fun i j => by simpa [hpdist,hrdist] using hw' i j⟩
        have hs0 : ∀ i j,i≠j → dist (p0 i) (p0 j)<dist (r0 i) (r0 j) := by
          intro i j hij
          rw [hpdist,hrdist]
          exact hs i j hij
        have hout := h3 n m hn hlarge p0 r0 ⟨j0,by simp [p0],by simp [r0]⟩ hbound hs0 hconn0 hmid0
        change volume (⋃ i,closedBall (p i-p j0) 1)≤volume (⋃ i,closedBall (r i-r j0) 1) at hout
        rw [translate_union_volume,translate_union_volume] at hout
        exact hout
      · push Not at hconn
        obtain ⟨T,hT,hTu,hcut⟩ := hconn
        let R := Finset.univ\T
        have hTproper : T⊂(Finset.univ:Finset (Fin m)) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hTu⟩
        have hTcard : T.card< m := by simpa using Finset.card_lt_card hTproper
        have hRcard : R.card< m := by
          simpa [R] using Finset.card_lt_card (Finset.sdiff_ssubset (Finset.subset_univ T) hT)
        have hTineq := ih T.card hTcard
          (fun i => p (T.orderEmbOfFin rfl i)) (fun i => r (T.orderEmbOfFin rfl i)) (fun i j => hex _ _)
        have hRineq := ih R.card hRcard
          (fun i => p (R.orderEmbOfFin rfl i)) (fun i => r (R.orderEmbOfFin rfl i)) (fun i j => hex _ _)
        rw [union_reindex,union_reindex] at hTineq hRineq
        have hdis := disjoint_q_cut T r hcut
        have hmeas : MeasurableSet (⋃ i∈R,closedBall (r i) 1) :=
          MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => isClosed_closedBall.measurableSet
        calc
          _ = volume ((⋃ i∈T,closedBall (p i) 1) ∪ (⋃ i∈R,closedBall (p i) 1)) := by rw [split_union T p]
          _ ≤ volume (⋃ i∈T,closedBall (p i) 1) + volume (⋃ i∈R,closedBall (p i) 1) :=
            measure_union_le _ _
          _ ≤ volume (⋃ i∈T,closedBall (r i) 1) + volume (⋃ i∈R,closedBall (r i) 1) :=
            add_le_add hTineq hRineq
          _ = _ := by rw [←measure_union hdis hmeas,←split_union T r]
    · unfold Function.Injective at hqi
      push Not at hqi
      obtain ⟨i,j,hqeq,hij⟩ := hqi
      have hpeq : p i=p j := dist_eq_zero.mp (le_antisymm (by simpa [hqeq] using hexp i j) dist_nonneg)
      let T := Finset.univ.erase j
      have hTcard : T.card< m := by
        dsimp [T]
        rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
        omega
      have ht := ih T.card hTcard
        (fun k => p (T.orderEmbOfFin rfl k)) (fun k => q (T.orderEmbOfFin rfl k)) (fun i j => hexp _ _)
      rw [union_reindex,union_reindex] at ht
      rw [erase_duplicate_union p i j hij hpeq,erase_duplicate_union q i j hij hqeq]
      exact ht

end OMA.R_opg_kneser_poulsen_conjecture_R1_H2_R1
