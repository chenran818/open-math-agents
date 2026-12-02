import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2

/-! Finite codegree second-moment argument for the projected triangle indices.
The explicit disjointness condition alone suffices; the coloring is unused. -/
open Finset SimpleGraph.TripartiteFromTriangles EuclideanGeometry
open scoped Classical

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1
  intro δ hδ
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (6000/δ^2)
  refine ⟨N,fun S T hn hd hden _ => ?_⟩
  let U := S.attach
  let n : ℝ := S.card
  have hU : (U.card:ℝ)=n := by simp [U,n]
  have hNn : 6000/δ^2<n := by
    dsimp [n]
    exact hN.trans_le (by exact_mod_cast hn)
  have hnpos : 0<n := (by positivity : 0<6000/δ^2).trans hNn
  let a : ℝ := δ^2/6000
  have ha : 0<a := by dsimp [a]; positivity
  have han : 1<a*n := by
    have h := (div_lt_iff₀ (by positivity : 0<δ^2)).mp hNn
    dsimp [a]
    nlinarith
  let r (x y : S) : Prop := ∃ w,(x,y,w)∈T
  let v (x y : S) : ℝ := if r x y then 1 else 0
  let d (y : S) : ℝ := ∑ x∈U,v x y
  let C (x x' : S) : ℝ := ((U.filter fun y => r x y ∧ r x' y).card:ℝ)
  have hsum : (T.card:ℝ)=∑ y∈U,d y := by
    let proj (z : S × S × S) : S × S := (z.2.1,z.1)
    have hI : (T : Set (S × S × S)).InjOn proj := by
      rintro ⟨x,y,z⟩ h1 ⟨x',y',z'⟩ h2 heq
      change (y,x)=(y',x') at heq
      obtain ⟨hy,hx⟩ := Prod.mk.inj heq
      subst y'
      subst x'
      have hz := hd.inj₂ h1 h2
      subst z'
      rfl
    have hcard : (T.image proj).card=T.card := card_image_of_injOn hI
    have hA : T.image proj = (U ×ˢ U).filter fun p => r p.2 p.1 := by
      ext p
      rcases p with ⟨y,x⟩
      simp only [mem_image,mem_filter,mem_product,U,mem_attach,true_and]
      constructor
      · rintro ⟨⟨x',y',z⟩,hz,h⟩
        change (y',x')=(y,x) at h
        obtain ⟨hy,hx⟩ := Prod.mk.inj h
        subst y'
        subst x'
        exact ⟨z,hz⟩
      · rintro ⟨w,hw⟩
        exact ⟨(x,y,w),hw,rfl⟩
    rw [←hcard,hA,←sum_boole,Finset.sum_product]
  have hC (x x' : S) : C x x'=∑ y∈U,v x y*v x' y := by
    dsimp only [C]
    rw [←sum_boole]
    apply sum_congr rfl
    intro y _
    by_cases h : r x y <;> by_cases h' : r x' y <;> simp [v,h,h']
  have hdouble : ∑ x∈U,∑ x'∈U,C x x' = ∑ y∈U,(d y)^2 := calc
    _ = ∑ x∈U,∑ x'∈U,∑ y∈U,v x y*v x' y := by
      simp only [hC]
    _ = ∑ x∈U,∑ y∈U,∑ x'∈U,v x y*v x' y := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ y∈U,∑ x∈U,∑ x'∈U,v x y*v x' y := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro y _
      simp only [d,pow_two,sum_mul,mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro z _
      exact mul_comm _ _
  have hcs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) d
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hU] at hcs
  rw [←hsum,←hdouble] at hcs
  by_contra! hbad
  have hbad' (x x' : S) (hne : x≠x') : C x x'<a*n := hbad x x' hne
  have hdiag (x : S) : C x x≤n := by
    have h := card_le_card (filter_subset (fun y => r x y ∧ r x y) U)
    change (↑((U.filter fun y => r x y ∧ r x y).card):ℝ)≤n
    rw [←hU]
    exact_mod_cast h
  have hrow (x : S) (hx : x∈U) : ∑ x'∈U,C x x' ≤ n+n*(a*n) := by
    have h : ∑ x'∈U.erase x,C x x'≤n*(a*n) := calc
      _ ≤ ∑ _x'∈U.erase x,a*n := sum_le_sum fun x' hx' =>
        (hbad' x x' (mem_erase.mp hx').1.symm).le
      _ = ((U.erase x).card:ℝ)*(a*n) := by simp
      _ ≤ n*(a*n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [←hU]
        exact_mod_cast card_le_card (erase_subset x U)
    rw [←sum_erase_add _ _ hx]
    linarith [hdiag x]
  have hbound : ∑ x∈U,∑ x'∈U,C x x' ≤ n*(n+n*(a*n)) := calc
    _ ≤ ∑ _x∈U,(n+n*(a*n)) := sum_le_sum hrow
    _ = _ := by simp [hU]; ring
  have hn2 : n^2≤a*n^3 := by
    have hh := mul_le_mul_of_nonneg_right han.le (sq_nonneg n)
    nlinarith
  have hbound' : ∑ x∈U,∑ x'∈U,C x x' ≤ 2*a*n^3 := by
    linarith [hbound,hn2,show n*(n+n*(a*n))=n^2+a*n^3 by ring]
  have hden' : (δ/54*n^2)^2≤(T.card:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hden 2
  have hfinal := hden'.trans (hcs.trans (mul_le_mul_of_nonneg_left hbound' hnpos.le))
  dsimp [a] at hfinal
  have hp : 0<δ^2*n^4 := by positivity
  nlinarith

