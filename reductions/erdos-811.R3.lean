import OMAStatements.S_erdos_811

-- Reduction erdos-811.R3 of Erdős Problem 811
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_erdos_811_R3

open OMA.S_erdos_811
open Finset
open scoped Pointwise

/-- Equal-cardinality, symmetric special case of Hamidoune–Rødseth,
An inverse theorem mod p (2000), Theorem 3. -/
def H1 : Prop :=
  ∀ (p d : ℕ), p.Prime → p = 6*d+1 → 4≤d →
    ∀ (A B : Finset (ZMod p)), A.card=d → B.card=d →
      (∀ x∈A,-x∈A) → (∀ x∈B,-x∈B) →
      0∉A → 0∉B → Disjoint A B → (A+B).card=2*d →
      ∃ (a b r : ZMod p) (i j : ℕ), r≠0 ∧ i≤d ∧ j≤d ∧
        A = ((range (d+1)).erase i).image (fun k : ℕ => a+(k:ZMod p)*r) ∧
        B = ((range (d+1)).erase j).image (fun k : ℕ => b+(k:ZMod p)*r)

/-- Residual composite-order case. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n≥N, n%6=1 → ¬Nat.Prime n →
    ∀ c : Sym2 (Fin n)→Fin 6, Balanced c → ∃ f, RainbowC6 c f

/-- Residual prime-order case excluding difference colorings in any cyclic coordinates. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ n≥N, n%6=1 → Nat.Prime n →
    ∀ c : Sym2 (Fin n)→Fin 6, Balanced c →
      (¬∃ (e : Fin n ≃ ZMod n) (q : ZMod n→Fin 6),
        ∀ x y : Fin n, x≠y → c s(x,y)=q (e y-e x)) →
      ∃ f, RainbowC6 c f

set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_811.main := by
  intro h1 h2 h3
  classical
  have neg_pair_card_even {p : ℕ} (hp : p % 2 = 1) (S : Finset (ZMod p))
      (hs : ∀ x ∈ S, -x ∈ S) (hz : 0 ∉ S) : Even S.card := by
    classical
    let T := S.filter fun x => x.val < (-x).val
    haveI : NeZero p := ⟨by omega⟩
    let U := T.image fun x => -x
    have hne : ∀ x ∈ S, x.val ≠ (-x).val := by
      intro x hx he
      have he' : -x = x := ZMod.val_injective p he.symm
      rcases (ZMod.neg_eq_self_iff x).mp he' with h | h
      · exact hz (h ▸ hx)
      · omega
    have hdis : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro x hx hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
      have hh := (mem_filter.mp hy).2
      have hh' := (mem_filter.mp hx).2
      simp at hh'
      omega
    have hcover : T ∪ U = S := by
      ext x
      constructor
      · intro hx
        rcases mem_union.mp hx with ht | hu
        · exact (mem_filter.mp ht).1
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
          exact hs y (mem_filter.mp hy).1
      · intro hx
        by_cases h : x.val < (-x).val
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
        · apply mem_union_right
          apply mem_image.mpr
          refine ⟨-x,mem_filter.mpr ⟨hs x hx,?_⟩,by simp⟩
          simp only [neg_neg]
          have := hne x hx
          omega
    have hu : U.card = T.card := card_image_of_injective _ neg_injective
    rw [← hcover, card_union_of_disjoint hdis, hu]
    exact ⟨T.card, by omega⟩

  let ap {p : ℕ} (a r : ZMod p) (m : ℕ) : Finset (ZMod p) :=
    (range m).image fun i : ℕ => a + (i : ZMod p)*r

  let pap {p : ℕ} (a r : ZMod p) (m j : ℕ) : Finset (ZMod p) :=
    ((range m).erase j).image fun i : ℕ => a + (i : ZMod p)*r

  have ap_mem {p : ℕ} {x a r : ZMod p} {m : ℕ} : x∈ap a r m ↔
      ∃ i : ℕ, i < m ∧ a+(i:ZMod p)*r=x := by simp [ap]
  have pap_mem {p : ℕ} {x a r : ZMod p} {m j : ℕ} : x∈pap a r m j ↔
      ∃ i : ℕ, i < m ∧ i ≠ j ∧ a+(i:ZMod p)*r=x := by
    simp only [pap,mem_image,mem_erase,mem_range]
    constructor
    · rintro ⟨i,⟨h1,h2⟩,h3⟩; exact ⟨i,h2,h1,h3⟩
    · rintro ⟨i,h1,h2,h3⟩; exact ⟨i,⟨h2,h1⟩,h3⟩

  have ap_inj {p : ℕ} (hp : p.Prime) {a r : ZMod p} (hr:r ≠ 0) {m:ℕ} (hm:m ≤ p) :
      Set.InjOn (fun i : ℕ => a+(i:ZMod p)*r) (↑(range m) : Set ℕ) := by
    haveI : Fact p.Prime := ⟨hp⟩
    intro i hi j hj he
    have h : (i : ZMod p) = (j : ZMod p) := mul_right_cancel₀ hr (add_left_cancel he)
    have hi' : i < p := lt_of_lt_of_le (mem_range.mp hi) hm
    have hj' : j < p := lt_of_lt_of_le (mem_range.mp hj) hm
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] using hv

  have ap_card {p : ℕ} (hp : p.Prime) {a r : ZMod p} (hr:r ≠ 0) {m:ℕ} (hm:m ≤ p) :
      (ap a r m).card=m := by
    change ((range m).image (fun i : ℕ => a+(i:ZMod p)*r)).card=m
    rw [card_image_of_injOn (ap_inj hp hr hm),card_range]

  have pap_subset {p : ℕ} (a r : ZMod p) (m j:ℕ) : pap a r m j ⊆ ap a r m := by
    intro x hx
    obtain ⟨i,hi,_,he⟩ := pap_mem.mp hx
    exact ap_mem.mpr ⟨i,hi,he⟩

  have end_center {p : ℕ} (hp : p.Prime) {a r : ZMod p} (hr:r ≠ 0)
      {m:ℕ} (hm:0 < m) (hmp:2*m < p)
      (h1 : -a ∈ ap a r m) (h2 : -(a+((m-1:ℕ):ZMod p)*r) ∈ ap a r m) :
      a+a+((m-1:ℕ):ZMod p)*r=0 := by
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨i,hi,he⟩ := ap_mem.mp h1
    obtain ⟨j,hj,hf⟩ := ap_mem.mp h2
    have h : ((i:ZMod p) - (j:ZMod p))*r = ((m-1:ℕ):ZMod p)*r := by
      linear_combination he-hf
    have hc := mul_right_cancel₀ hr h
    have hx : (i:ZMod p) = ((m-1+j:ℕ):ZMod p) := by
      push_cast
      linear_combination hc
    have hval := congrArg ZMod.val hx
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show i < p by omega),Nat.mod_eq_of_lt (show m-1+j < p by omega)] at hval
    have hij : i=m-1 := by omega
    rw [hij] at he
    linear_combination he

  have pap_zero_ap {p : ℕ} (a r:ZMod p) (d:ℕ) :
      pap a r (d+1) 0 = ap (a+r) r d := by
    ext x
    rw [pap_mem,ap_mem]
    constructor
    · rintro ⟨i,hi,hz,he⟩
      refine ⟨i-1,by omega,?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
      linear_combination he
    · rintro ⟨i,hi,he⟩
      refine ⟨i+1,by omega,by omega,?_⟩
      push_cast
      linear_combination he

  have pap_last_ap {p : ℕ} (a r:ZMod p) (d:ℕ) :
      pap a r (d+1) d = ap a r d := by
    ext x
    rw [pap_mem,ap_mem]
    constructor
    · rintro ⟨i,hi,hz,he⟩; exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,by omega,he⟩

  have shape {p d : ℕ} (hp:p.Prime) (hpd:p=6*d+1) (hd:4 ≤ d)
      (S:Finset (ZMod p)) (hS:S.card=d) (hneg:∀ x∈S,-x∈S) (hn:0∉S)
      (a r:ZMod p) (hr:r ≠ 0) (j:ℕ) (hj:j ≤ d) (heq:S=pap a r (d+1) j) :
      (∃ b:ZMod p, S=ap b r d ∧ b+b+((d-1:ℕ):ZMod p)*r=0) ∨
      (S=pap a r (d+1) (d/2) ∧ a+a+(d:ZMod p)*r=0) := by
    haveI : Fact p.Prime := ⟨hp⟩
    have apcase : ∀ b:ZMod p, S=ap b r d →
        ∃ b:ZMod p, S=ap b r d ∧ b+b+((d-1:ℕ):ZMod p)*r=0 := by
      intro b hb
      refine ⟨b,hb,end_center hp hr (by omega) (by omega) ?_ ?_⟩
      · rw [← hb]
        apply hneg
        rw [hb]
        exact ap_mem.mpr ⟨0,by omega,by simp⟩
      · rw [← hb]
        apply hneg
        rw [hb]
        exact ap_mem.mpr ⟨d-1,by omega,rfl⟩
    by_cases hj0:j=0
    · left
      apply apcase (a+r)
      simpa [hj0,pap_zero_ap] using heq
    by_cases hjd:j=d
    · left
      apply apcase a
      simpa [hjd,pap_last_ap] using heq
    right
    have hcen : a+a+(d:ZMod p)*r=0 := by
      apply end_center hp hr (m:=d+1) (by omega) (by omega)
      · apply pap_subset a r (d+1) j
        rw [← heq]
        apply hneg
        rw [heq]
        exact pap_mem.mpr ⟨0,by omega,Ne.symm hj0,by simp⟩
      · simpa using (show -(a+(d:ZMod p)*r) ∈ ap a r (d+1) from by
          apply pap_subset a r (d+1) j
          rw [← heq]
          apply hneg
          rw [heq]
          exact pap_mem.mpr ⟨d,by omega,Ne.symm hjd,rfl⟩)
    have htwo : d%2=0 := by
      obtain ⟨k,hk⟩ := neg_pair_card_even (by omega : p%2=1) S hneg hn
      omega
    have hmid : a+((d/2:ℕ):ZMod p)*r=0 := by
      have hd2 : d=2*(d/2) := by omega
      have hh : (2:ZMod p) ≠ 0 := by
        intro h
        have hv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by decide : 0 < 2) hv
        omega
      apply (mul_right_cancel₀ hh)
      rw [zero_mul]
      have hd2' : (d:ZMod p)=2*((d/2:ℕ):ZMod p) := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hd2
        simpa using hcast
      rw [hd2'] at hcen
      linear_combination hcen
    have hjmid : j=d/2 := by
      by_contra h
      apply hn
      rw [heq]
      exact pap_mem.mpr ⟨d/2,by omega,Ne.symm h,hmid⟩
    exact ⟨hjmid ▸ heq,hcen⟩


  have sum_ap {p:ℕ} (a r:ZMod p) (m:ℕ) (hm : 0 < m) :
      ap a r m + ap a r m = ap (a+a) r (2*m-1) := by
    ext x
    rw [ap_mem]
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨i,hi,rfl⟩ := ap_mem.mp hu
      obtain ⟨j,hj,rfl⟩ := ap_mem.mp hv
      refine ⟨i+j,by omega,?_⟩
      push_cast
      ring
    · rintro ⟨k,hk,rfl⟩
      let i := min k (m-1)
      let j := k-i
      have hi : i < m := by dsimp [i]; omega
      have hj : j < m := by dsimp [j,i]; omega
      have hs : i+j=k := by dsimp [j,i]; omega
      refine Finset.mem_add.mpr ⟨a+(i:ZMod p)*r,ap_mem.mpr ⟨i,hi,rfl⟩,
        a+(j:ZMod p)*r,ap_mem.mpr ⟨j,hj,rfl⟩,?_⟩
      have hc := congrArg (fun n:ℕ => (n:ZMod p)) hs
      push_cast at hc
      linear_combination hc*r

  have sum_punctured {p:ℕ} (a r:ZMod p) (d:ℕ) (hd:4 ≤ d) (he:d%2=0) :
      pap a r (d+1) (d/2) + pap a r (d+1) (d/2) = ap (a+a) r (2*d+1) := by
    ext x
    rw [ap_mem]
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hx
      obtain ⟨i,hi,_,rfl⟩ := pap_mem.mp hu
      obtain ⟨j,hj,_,rfl⟩ := pap_mem.mp hv
      refine ⟨i+j,by omega,?_⟩
      push_cast
      ring
    · rintro ⟨k,hk,rfl⟩
      have decomp : ∃ i j : ℕ, i ≤ d ∧ j ≤ d ∧ i ≠ d/2 ∧ j ≠ d/2 ∧ i+j=k := by
        by_cases h1 : k=d/2
        · exact ⟨1,k-1,by omega,by omega,by omega,by omega,by omega⟩
        by_cases h2 : k=d+d/2
        · exact ⟨d-1,d/2+1,by omega,by omega,by omega,by omega,by omega⟩
        exact ⟨min k d,k-min k d,by omega,by omega,by omega,by omega,by omega⟩
      obtain ⟨i,j,hi,hj,hin,hjn,hs⟩ := decomp
      refine Finset.mem_add.mpr ⟨a+(i:ZMod p)*r,pap_mem.mpr ⟨i,by omega,hin,rfl⟩,
        a+(j:ZMod p)*r,pap_mem.mpr ⟨j,by omega,hjn,rfl⟩,?_⟩
      have hc := congrArg (fun n:ℕ => (n:ZMod p)) hs
      push_cast at hc
      linear_combination hc*r

  have inverse_corollary {p d:ℕ} (hp:p.Prime) (hpd:p=6*d+1) (hd:4 ≤ d)
      (A B:Finset (ZMod p)) (hA:A.card=d) (hB:B.card=d)
      (hAn:∀ x∈A,-x∈A) (hBn:∀ x∈B,-x∈B) (hAz:0∉A) (hBz:0∉B)
      (hdis:Disjoint A B)
      (a b r:ZMod p) (hr:r ≠ 0) (i j:ℕ) (hi:i ≤ d) (hj:j ≤ d)
      (hAe:A=pap a r (d+1) i) (hBe:B=pap b r (d+1) j) :
      (((A+A).card=2*d-1 ∧ (B+B).card=2*d+1) ∨
         ((A+A).card=2*d+1 ∧ (B+B).card=2*d-1)) := by
    haveI : Fact p.Prime := ⟨hp⟩
    have he : d%2=0 := by
      obtain ⟨k,hk⟩ := neg_pair_card_even (by omega : p%2=1) A hAn hAz
      omega
    have htwo : (2:ZMod p) ≠ 0 := by
      intro h
      have hv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide : 0 < 2) hv
      omega
    have ne : A ≠ B := by
      intro h
      rw [h] at hdis
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
      exact (Finset.disjoint_left.mp hdis) hx hx
    have apdouble : ∀ a:ZMod p, (ap a r d + ap a r d).card=2*d-1 := by
      intro a
      rw [sum_ap a r d (by omega),ap_card hp hr (by omega)]
    have papdouble : ∀ a:ZMod p, (pap a r (d+1) (d/2) + pap a r (d+1) (d/2)).card=2*d+1 := by
      intro a
      rw [sum_punctured a r d hd he,ap_card hp hr (by omega)]
    rcases shape hp hpd hd A hA hAn hAz a r hr i hi hAe with ⟨a',ha',hac⟩|⟨ha',hac⟩
    · rcases shape hp hpd hd B hB hBn hBz b r hr j hj hBe with ⟨b',hb',hbc⟩|⟨hb',hbc⟩
      · exfalso
        apply ne
        have h : a'=b' := by
          apply mul_left_cancel₀ htwo
          linear_combination hac-hbc
        rw [ha',hb',h]
      · left
        rw [ha',hb']
        exact ⟨apdouble _,papdouble _⟩
    · rcases shape hp hpd hd B hB hBn hBz b r hr j hj hBe with ⟨b',hb',hbc⟩|⟨hb',hbc⟩
      · right
        rw [ha',hb']
        exact ⟨papdouble _,apdouble _⟩
      · exfalso
        apply ne
        have h : a=b := by
          apply mul_left_cancel₀ htwo
          linear_combination hac-hbc
        rw [ha',hb',h]


  have pair_sum_lower {p d : ℕ} (hp : p.Prime) (hpd : p = 6*d+1) (hd : 0 < d)
      (A B : Finset (ZMod p)) (hA : A.card = d) (hB : B.card = d)
      (hAn : ∀ x ∈ A, -x ∈ A) (hBn : ∀ x ∈ B, -x ∈ B)
      (hdis : Disjoint A B) : 2*d ≤ (A+B).card := by
    classical
    have hn : (A+B : Finset (ZMod p)).Nonempty := by
      apply Finset.add_nonempty.mpr
      exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩
    have hs : ∀ x ∈ A+B, -x ∈ A+B := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      rw [neg_add]
      exact Finset.add_mem_add (hAn _ ha) (hBn _ hb)
    have hz : 0 ∉ A+B := by
      intro hx
      obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_add.mp hx
      have he : -b = a := by apply neg_eq_of_add_eq_zero_right; simpa [add_comm] using hab
      exact (Finset.disjoint_left.mp hdis) ha (he ▸ hBn _ hb)
    have hev := neg_pair_card_even (by omega : p%2=1) (A+B) hs hz
    obtain ⟨q,hq⟩ := hev
    have hcd := ZMod.cauchy_davenport hp (card_pos.mp (by omega : 0<A.card)) (card_pos.mp (by omega : 0<B.card))
    omega

  -- A pair-sum of extremal size is required to join opposite doubling types.
  have sum_zero_of_inverse {p d : ℕ} (hp : p.Prime) (hpd : p=6*d+1) (hd : 4≤d)
      (A : Fin 6 → Finset (ZMod p)) (hc : ∀ i, (A i).card=d)
      (hs : ∀ i x, x ∈ A i → -x ∈ A i)
      (hdis : ∀ i j, i≠j → Disjoint (A i) (A j))
      (hinv : ∀ i j, i≠j → (A i + A j).card=2*d →
        (((A i+A i).card=2*d-1 ∧ (A j+A j).card=2*d+1) ∨
         ((A i+A i).card=2*d+1 ∧ (A j+A j).card=2*d-1))) :
      ∃ x : Fin 6 → ZMod p, (∀ i, x i ∈ A i) ∧ ∑ i, x i = 0 := by
    classical
    haveI : NeZero p := ⟨hp.ne_zero⟩
    by_contra hnone
    push_neg at hnone
    have hlower : ∀ i j, i≠j → 2*d ≤ (A i+A j).card :=
      fun i j h => pair_sum_lower hp hpd (by omega) _ _ (hc _) (hc _) (hs _) (hs _) (hdis _ _ h)
    have hev : ∀ i j, i≠j → Even (A i+A j).card := by
      intro i j hij
      refine neg_pair_card_even (by omega : p%2=1) (A i+A j) ?_ ?_
      · intro x hx
        obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
        rw [neg_add]
        exact Finset.add_mem_add (hs _ _ ha) (hs _ _ hb)
      · intro hz
        obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_add.mp hz
        have he : -b = a := by apply neg_eq_of_add_eq_zero_right; simpa [add_comm] using hab
        exact (Finset.disjoint_left.mp (hdis i j hij)) ha (he ▸ hs _ _ hb)
    have htriple : ∀ i j k, i≠j → j≠k → i≠k →
        2*d < (A i+A j).card ∨ 2*d < (A j+A k).card ∨ 2*d < (A i+A k).card := by
      intro i j k hij hjk hik
      by_contra! h
      have e1 := hinv i j hij (by have := hlower i j hij; omega)
      have e2 := hinv j k hjk (by have := hlower j k hjk; omega)
      have e3 := hinv i k hik (by have := hlower i k hik; omega)
      rcases e1 with h1|h1 <;> rcases e2 with h2|h2 <;> rcases e3 with h3|h3 <;> omega
    have hper : ∀ σ : Equiv.Perm (Fin 6),
        ¬ (2*d < (A (σ 0)+A (σ 1)).card ∧ 2*d < (A (σ 2)+A (σ 3)).card) := by
      intro σ hh
      let P := A (σ 0)+A (σ 1)
      let Q := A (σ 2)+A (σ 3)
      let R := A (σ 4)+A (σ 5)
      have hP : 2*d+2 ≤ P.card := by
        have := hev (σ 0) (σ 1) (σ.injective.ne (by decide))
        rcases this with ⟨q,hq⟩
        dsimp [P]
        omega
      have hQ : 2*d+2 ≤ Q.card := by
        have := hev (σ 2) (σ 3) (σ.injective.ne (by decide))
        rcases this with ⟨q,hq⟩
        dsimp [Q]
        omega
      have hR : 2*d ≤ R.card := hlower _ _ (σ.injective.ne (by decide))
      have hPQ : min p (P.card+Q.card-1) ≤ (P+Q).card :=
        ZMod.cauchy_davenport hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
      have hPQR : min p ((P+Q).card+R.card-1) ≤ ((P+Q)+R).card :=
        ZMod.cauchy_davenport hp (card_pos.mp (by omega)) (card_pos.mp (by omega))
      have hfull : p ≤ ((P+Q)+R).card := by omega
      have huni : (P+Q)+R = univ := by
        apply eq_univ_of_card
        rw [ZMod.card]
        exact le_antisymm (by simpa using Finset.card_le_univ ((P+Q)+R)) hfull
      have hz : 0 ∈ (P+Q)+R := by rw [huni]; exact mem_univ _
      obtain ⟨u,hu,v,hv,hev⟩ := Finset.mem_add.mp hz
      obtain ⟨r,hr,s,hs',rfl⟩ := Finset.mem_add.mp hu
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (show r∈A (σ 0)+A (σ 1) from hr)
      obtain ⟨c,hc',e,he,rfl⟩ := Finset.mem_add.mp (show s∈A (σ 2)+A (σ 3) from hs')
      obtain ⟨f,hf,g,hg,rfl⟩ := Finset.mem_add.mp (show v∈A (σ 4)+A (σ 5) from hv)
      let z : Fin 6 → ZMod p := ![a,b,c,e,f,g]
      let x : Fin 6 → ZMod p := z ∘ σ.symm
      have hmem : ∀ i, x i ∈ A i := by
        intro i
        obtain ⟨j,rfl⟩ := σ.surjective i
        simp only [x,Function.comp_apply,Equiv.symm_apply_apply]
        fin_cases j <;> assumption
      apply hnone x hmem
      have hsum : ∑ i, x i = ∑ i, z i := Equiv.sum_comp σ.symm z
      rw [hsum,Fin.sum_univ_six]
      dsimp [z]
      linear_combination hev
    have hleft := htriple 0 1 2 (by decide) (by decide) (by decide)
    have hright := htriple 3 4 5 (by decide) (by decide) (by decide)
    -- Pick a large pair in each disjoint triple and extend to a permutation.
    rcases hleft with hl|hl|hl <;> rcases hright with hr|hr|hr
    · exact hper (Equiv.ofBijective (![0 ,1 ,3 ,4 ,2 ,5] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![0 ,1 ,4 ,5 ,2 ,3] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![0 ,1 ,3 ,5 ,2 ,4] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![1 ,2 ,3 ,4 ,0 ,5] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![1 ,2 ,4 ,5 ,0 ,3] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![1 ,2 ,3 ,5 ,0 ,4] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![0 ,2 ,3 ,4 ,1 ,5] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![0 ,2 ,4 ,5 ,1 ,3] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩
    · exact hper (Equiv.ofBijective (![0 ,2 ,3 ,5 ,1 ,4] : Fin 6 → Fin 6) (by decide)) ⟨hl,hr⟩


  let partialSums {p : ℕ} (a : Fin 6 → ZMod p) : Fin 6 → ZMod p :=
    ![0, a 0, a 0+a 1, a 0+a 1+a 2, a 0+a 1+a 2+a 3, a 0+a 1+a 2+a 3+a 4]

  have prefix_inj {p : ℕ} (a : Fin 6 → ZMod p)
      (ht : ∑ i, a i=0) (hn : ∀ i, a i≠0) (hpair : ∀ i j, i≠j → a i+a j≠0)
      (h0 : a 0+a 1+a 2≠0) (h1 : a 1+a 2+a 3≠0) (h2 : a 2+a 3+a 4≠0) :
      Function.Injective (partialSums a) := by
    rw [Fin.sum_univ_six] at ht
    intro i j he
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals dsimp [partialSums] at he
    · exact False.elim (by apply hn 0; linear_combination -he)
    · exact False.elim (by apply hpair 0 1 (by decide); linear_combination -he)
    · exact False.elim (by apply h0; linear_combination -he)
    · exact False.elim (by apply hpair 4 5 (by decide); linear_combination ht + he)
    · exact False.elim (by apply hn 5; linear_combination ht + he)
    · exact False.elim (by apply hn 0; linear_combination he)
    · exact False.elim (by apply hn 1; linear_combination -he)
    · exact False.elim (by apply hpair 1 2 (by decide); linear_combination -he)
    · exact False.elim (by apply h1; linear_combination -he)
    · exact False.elim (by apply hpair 0 5 (by decide); linear_combination ht + he)
    · exact False.elim (by apply hpair 0 1 (by decide); linear_combination he)
    · exact False.elim (by apply hn 1; linear_combination he)
    · exact False.elim (by apply hn 2; linear_combination -he)
    · exact False.elim (by apply hpair 2 3 (by decide); linear_combination -he)
    · exact False.elim (by apply h2; linear_combination -he)
    · exact False.elim (by apply h0; linear_combination he)
    · exact False.elim (by apply hpair 1 2 (by decide); linear_combination he)
    · exact False.elim (by apply hn 2; linear_combination he)
    · exact False.elim (by apply hn 3; linear_combination -he)
    · exact False.elim (by apply hpair 3 4 (by decide); linear_combination -he)
    · exact False.elim (by apply hpair 4 5 (by decide); linear_combination ht - he)
    · exact False.elim (by apply h1; linear_combination he)
    · exact False.elim (by apply hpair 2 3 (by decide); linear_combination he)
    · exact False.elim (by apply hn 3; linear_combination he)
    · exact False.elim (by apply hn 4; linear_combination -he)
    · exact False.elim (by apply hn 5; linear_combination ht - he)
    · exact False.elim (by apply hpair 0 5 (by decide); linear_combination ht - he)
    · exact False.elim (by apply h2; linear_combination he)
    · exact False.elim (by apply hpair 3 4 (by decide); linear_combination he)
    · exact False.elim (by apply hn 4; linear_combination he)

  have reorder_prefix {p : ℕ} (a : Fin 6 → ZMod p) (ht : ∑ i, a i=0)
      (hn : ∀ i, a i≠0) (hpair : ∀ i j, i≠j → a i+a j≠0) (hi : Function.Injective a) :
      ∃ σ : Equiv.Perm (Fin 6), Function.Injective (partialSums (a ∘ σ)) := by
    have aux : ∀ σ : Equiv.Perm (Fin 6),
        a (σ 0)+a (σ 1)+a (σ 2) ≠ 0 → a (σ 1)+a (σ 2)+a (σ 3) ≠ 0 →
        a (σ 2)+a (σ 3)+a (σ 4) ≠ 0 → Function.Injective (partialSums (a ∘ σ)) := by
      intro σ h0 h1 h2
      apply prefix_inj
      · exact (Equiv.sum_comp σ a).trans ht
      · exact fun i => hn (σ i)
      · exact fun i j hij => hpair _ _ (σ.injective.ne hij)
      · exact h0
      · exact h1
      · exact h2
    have htotal := ht
    rw [Fin.sum_univ_six] at ht
    by_cases h0 : a 0+a 1+a 2=0
    · let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![0,3,1,4,2,5] (by decide)
      refine ⟨σ,aux σ ?_ ?_ ?_⟩
      all_goals dsimp [σ]; intro h
      · exact (show (3:Fin 6) ≠ 2 from by decide) (hi (by linear_combination h-h0))
      · exact (show (1:Fin 6) ≠ 5 from by decide) (hi (by linear_combination h+h0-ht))
      · exact (show (4:Fin 6) ≠ 0 from by decide) (hi (by linear_combination h-h0))
    by_cases h1 : a 1+a 2+a 3=0
    · let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1,0,2,4,3,5] (by decide)
      refine ⟨σ,aux σ ?_ ?_ ?_⟩
      all_goals dsimp [σ]; intro h
      · exact (show (0:Fin 6) ≠ 3 from by decide) (hi (by linear_combination h-h1))
      · exact (show (2:Fin 6) ≠ 5 from by decide) (hi (by linear_combination h+h1-ht))
      · exact (show (4:Fin 6) ≠ 1 from by decide) (hi (by linear_combination h-h1))
    by_cases h2 : a 2+a 3+a 4=0
    · let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2,0,3,1,4,5] (by decide)
      refine ⟨σ,aux σ ?_ ?_ ?_⟩
      all_goals dsimp [σ]; intro h
      · exact (show (0:Fin 6) ≠ 4 from by decide) (hi (by linear_combination h-h2))
      · exact (show (3:Fin 6) ≠ 5 from by decide) (hi (by linear_combination h+h2-ht))
      · exact (show (1:Fin 6) ≠ 2 from by decide) (hi (by linear_combination h-h2))
    exact ⟨Equiv.refl _,aux (Equiv.refl _) h0 h1 h2⟩


  have partialSums_diff {p:ℕ} (a : Fin 6→ZMod p) (h : ∑ i,a i=0) (i:Fin 6) :
      partialSums a (i+1) - partialSums a i = a i := by
    rw [Fin.sum_univ_six] at h
    fin_cases i <;> dsimp [partialSums] <;> try ring
    linear_combination -h

  have cayley_case {p:ℕ} (hp : p.Prime) (hmod:p%6=1) (hbig: 25≤p)
      (c : Sym2 (Fin p)→Fin 6) (hc:Balanced c)
      (e: Fin p ≃ ZMod p) (q:ZMod p→Fin 6)
      (hq: ∀ x y : Fin p, x≠y → c s(x,y) = q (e y-e x))
      (hinv : ∀ d, p=6*d+1 → 4≤d → ∀ A B : Finset (ZMod p),
        A.card=d → B.card=d → (∀ x∈A, -x∈A) → (∀ x∈B, -x∈B) →
        0 ∉ A → 0 ∉ B → Disjoint A B → (A+B).card=2*d →
        (((A+A).card=2*d-1 ∧ (B+B).card=2*d+1) ∨
         ((A+A).card=2*d+1 ∧ (B+B).card=2*d-1))) :
      ∃ f : Fin 6→Fin p, RainbowC6 c f := by
    classical
    haveI : NeZero p := ⟨hp.ne_zero⟩
    let d := p/6
    have hpd : p=6*d+1 := by dsimp [d]; omega
    have hd : 4≤d := by omega
    let A := fun i : Fin 6 => (univ : Finset (ZMod p)).filter fun z => z≠0 ∧ q z=i
    have hcard : ∀ i, (A i).card=d := by
      intro i
      let T := (univ : Finset (Fin p)).filter fun w => w≠e.symm 0 ∧ c s(e.symm 0,w)=i
      have hT : T.card=d := hc (e.symm 0) i
      have heq : T.map e.toEmbedding = A i := by
        ext z
        simp only [T,A,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨w,⟨hw,hc'⟩,rfl⟩
          have hne : e w≠0 := by intro h; apply hw; exact e.injective (by simpa using h)
          refine ⟨hne,?_⟩
          have h := hq (e.symm 0) w (Ne.symm hw)
          simpa [Equiv.apply_symm_apply,sub_zero,hc'] using h.symm
        · rintro ⟨hz,hz'⟩
          refine ⟨e.symm z,⟨e.symm.injective.ne hz,?_⟩,e.apply_symm_apply z⟩
          simpa [hz'] using hq (e.symm 0) (e.symm z) (e.symm.injective.ne (Ne.symm hz))
      rw [← heq,Finset.card_map,hT]
    have hzero : ∀ i, 0∉A i := by intro i; simp [A]
    have hneg : ∀ i x, x∈A i → -x∈A i := by
      intro i x hx
      have hx' := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr hx'.1,?_⟩
      have h1 := hq (e.symm 0) (e.symm x) (e.symm.injective.ne (Ne.symm hx'.1))
      have h2 := hq (e.symm x) (e.symm 0) (e.symm.injective.ne hx'.1)
      rw [Sym2.eq_swap] at h2
      simpa using h2.symm.trans (h1.trans (by simpa using hx'.2))
    have hdis : ∀ i j, i≠j → Disjoint (A i) (A j) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact hij ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
    have hInvA : ∀ i j, i≠j → (A i+A j).card=2*d →
        (((A i+A i).card=2*d-1 ∧ (A j+A j).card=2*d+1) ∨
         ((A i+A i).card=2*d+1 ∧ (A j+A j).card=2*d-1)) :=
      fun i j hij => hinv d hpd hd _ _ (hcard _) (hcard _) (hneg _) (hneg _) (hzero _) (hzero _) (hdis _ _ hij)
    obtain ⟨a,ha,hsum⟩ := sum_zero_of_inverse hp hpd hd A hcard hneg hdis hInvA
    have hn : ∀ i, a i ≠ 0 := by
      intro i hi
      exact hzero i (hi ▸ ha i)
    have hi : Function.Injective a := by
      intro i j hij
      by_contra hne
      exact (Finset.disjoint_left.mp (hdis i j hne)) (ha i) (hij.symm ▸ ha j)
    have hpair : ∀ i j, i≠j → a i + a j ≠ 0 := by
      intro i j hij h
      have he : -a j=a i := by apply neg_eq_of_add_eq_zero_right; simpa [add_comm] using h
      exact (Finset.disjoint_left.mp (hdis i j hij)) (ha i) (he ▸ hneg _ _ (ha j))
    obtain ⟨σ,hσ⟩ := reorder_prefix a hsum hn hpair hi
    let w := partialSums (a ∘ σ)
    let f := e.symm ∘ w
    have hf : Function.Injective f := e.symm.injective.comp hσ
    have hsum' : ∑ i,(a∘σ) i=0 := (Equiv.sum_comp σ a).trans hsum
    refine ⟨f,hf,?_⟩
    have hcol : ∀ i : Fin 6, c s(f i,f (i+1))=σ i := by
      intro i
      have hne : f i≠f (i+1) := hf.ne (by fin_cases i <;> decide)
      rw [hq _ _ hne]
      simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
      rw [show w (i+1)-w i=(a∘σ) i from partialSums_diff _ hsum' i]
      exact (mem_filter.mp (ha (σ i))).2.2
    intro i j hij
    exact σ.injective ((hcol i).symm.trans (hij.trans (hcol j)))


  obtain ⟨N2,h2⟩ := h2
  obtain ⟨N3,h3⟩ := h3
  refine ⟨max 25 (max N2 N3),?_⟩
  intro n hn hn6 c hc
  have hbig : 25≤n := by omega
  by_cases hp : Nat.Prime n
  · by_cases hcyc : ∃ (e : Fin n ≃ ZMod n) (q : ZMod n→Fin 6),
        ∀ x y : Fin n, x≠y → c s(x,y)=q (e y-e x)
    · obtain ⟨e,q,hq⟩ := hcyc
      apply cayley_case hp hn6 hbig c hc e q hq
      intro d hpd hd A B hA hB hAn hBn hAz hBz hdis hab
      obtain ⟨a,b,r,i,j,hr,hi,hj,ha,hb⟩ := h1 n d hp hpd hd A B hA hB hAn hBn hAz hBz hdis hab
      exact inverse_corollary hp hpd hd A B hA hB hAn hBn hAz hBz hdis a b r hr i j hi hj ha hb
    · exact h3 n (by omega) hn6 hp c hc hcyc
  · exact h2 n (by omega) hn6 hp c hc

end OMA.R_erdos_811_R3
