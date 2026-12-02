import OMAReductions.R_arxiv_1811_10503_R1

-- Reduction arxiv-1811.10503.R1.H2.R1 of step arxiv-1811.10503.R1.H2
-- Credit: @chenran818

namespace OMA.R_arxiv_1811_10503_R1_H2_R1

/-!
The nonabelian and infinite parts of Sun's conjecture reduce to finite abelian
groups. Positive commensurability of infinite-order elements is an equivalence
relation; a representative defines a positive rational size by common powers,
whether or not the group has unique roots. Select a maximum size for the last
position, and induct. Finite-order elements with exponent <= n generate the
same cyclic subgroup, because no prime <= n+1 divides their order. Model a
finite subset of such elements by single-coordinate elements of a finite
product of its cyclic subgroups; all original power collisions are preserved.
-/
open Finset

private theorem infinite_weights (G : Type) [Group G] :
    ∃ w : {a : G // orderOf a = 0} → ℚ,
      (∀ a, 0 < w a) ∧
      ∀ (a b : {a : G // orderOf a = 0}) (i j : ℕ), 0 < i → 0 < j →
        a.val^i=b.val^j → (i:ℚ)*w a=(j:ℚ)*w b := by
  classical
  let X := {a : G // orderOf a=0}
  let rel (a b : X) := ∃ m l : ℕ, 0 < m ∧ 0 < l ∧ a.val^m=b.val^l
  let s : Setoid X := {
    r := rel
    iseqv := {
      refl := fun a => ⟨1,1,by decide,by decide,rfl⟩
      symm := by
        rintro a b ⟨m,l,hm,hl,h⟩
        exact ⟨l,m,hl,hm,h.symm⟩
      trans := by
        rintro a b c ⟨m,l,hm,hl,h₁⟩ ⟨u,v,hu,hv,h₂⟩
        refine ⟨m*u,v*l,mul_pos hm hu,mul_pos hv hl,?_⟩
        rw [pow_mul,h₁,←pow_mul,mul_comm l u,pow_mul,h₂,←pow_mul]
    }}
  let ref (a : X) : X := (Quotient.mk s a).out
  have href (a : X) : rel a (ref a) := by
    have h : Quotient.mk s a = Quotient.mk s (ref a) := (Quotient.out_eq _).symm
    exact Quotient.exact h
  choose m l hm hl he using href
  let w (a : X) : ℚ := (l a:ℚ)/(m a:ℚ)
  refine ⟨w,fun a => div_pos (by exact_mod_cast hl a) (by exact_mod_cast hm a),?_⟩
  intro a b i j hi hj hab
  have hrel : rel a b := ⟨i,j,hi,hj,hab⟩
  have href_eq : ref a=ref b := congrArg Quotient.out (Quotient.sound (s:=s) hrel)
  have hpow : (ref a).val^(l a*i*m b)=(ref a).val^(l b*j*m a) := by
    calc
      _ = (a.val^m a)^(i*m b) := by rw [he a,←pow_mul]; congr 1; ring
      _ = (a.val^i)^(m a*m b) := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ = (b.val^j)^(m a*m b) := by rw [hab]
      _ = (b.val^m b)^(j*m a) := by rw [←pow_mul,←pow_mul]; congr 1; ring
      _ = _ := by rw [he b,←href_eq,←pow_mul]; congr 1; ring
  have hnat : l a*i*m b=l b*j*m a := by
    rwa [pow_eq_pow_iff_modEq, (ref a).property, Nat.modEq_zero_iff] at hpow
  have hrat : (l a:ℚ)*i*m b=(l b:ℚ)*j*m a := by exact_mod_cast hnat
  have hma : (m a:ℚ)≠0 := by exact_mod_cast (hm a).ne'
  have hmb : (m b:ℚ)≠0 := by exact_mod_cast (hm b).ne'
  dsimp [w]
  field_simp
  nlinarith only [hrat]

private theorem coprime_order_small {G : Type} [Group G] {n : ℕ}
    (hord : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    {g : G} (hg : orderOf g≠0) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    Nat.Coprime i (orderOf g) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpg
  have ho := orderOf_pow_orderOf_div hg hpg
  apply hord (g^(orderOf g / p))
  rw [ho,Finset.mem_Icc]
  exact ⟨hp.two_le, (Nat.le_of_dvd hi hpi).trans (by omega)⟩

private theorem zpowers_small {G : Type} [Group G] {n : ℕ}
    (hord : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    {g : G} (hg : orderOf g≠0) {i : ℕ} (hi : 0 < i) (hin : i ≤ n) :
    Subgroup.zpowers (g^i)=Subgroup.zpowers g := by
  apply le_antisymm
  · exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g i)
  · exact Subgroup.zpowers_le_of_mem (mem_zpowers_pow_iff.mpr
      (coprime_order_small hord hg hi hin).gcd_eq_one)

private theorem finite_collision_model {G : Type} [Group G] (A : Finset G) (n : ℕ)
    (hord : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (hA : ∀ a∈A, orderOf a≠0) :
    ∃ (K : Type) (_ : CommGroup K) (_ : Finite K) (e : A → K),
      Function.Injective e ∧ (∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1)) ∧
      ∀ (a b : A) (i j : ℕ), 0 < i → i ≤ n → 0 < j → j ≤ n →
        (a.val^i=b.val^j) → (e a)^i=(e b)^j := by
  classical
  let C := A.image Subgroup.zpowers
  have exists_rep (H : C) : ∃ a ∈ A, Subgroup.zpowers a = H.val := Finset.mem_image.mp H.property
  let (H : C) : IsCyclic ↥H.val := by
    obtain ⟨a,ha,he⟩ := exists_rep H
    rw [← he]
    exact Subgroup.isCyclic_zpowers a
  let (H : C) : CommGroup ↥H.val := IsCyclic.commGroup
  let (H : C) : Finite ↥H.val := by
    obtain ⟨a,ha,he⟩ := exists_rep H
    have hfa : IsOfFinOrder a := orderOf_pos_iff.mp (Nat.pos_of_ne_zero (hA a ha))
    rw [← he]
    exact Finite.of_equiv (Fin (orderOf a)) (finEquivZPowers hfa)
  let K := ∀ H : C, ↥H.val
  let _ : CommGroup K := inferInstanceAs (CommGroup (∀ H : C, ↥H.val))
  let _ : Finite K := inferInstanceAs (Finite (∀ H : C, ↥H.val))
  let e (a : A) (H : C) : ↥H.val :=
    if h : H.val = Subgroup.zpowers a.val then
      ⟨a.val, h.symm ▸ Subgroup.mem_zpowers a.val⟩
    else 1
  have he_apply (a : A) (H : C) (h : H.val = Subgroup.zpowers a.val) :
      ((e a H : H.val) : G) = a.val := by simp [e,h]
  have he_none (a : A) (H : C) (h : H.val ≠ Subgroup.zpowers a.val) :
      e a H = 1 := by simp [e,h]
  have hinj : Function.Injective e := by
    intro a b hab
    let Ha : C := ⟨Subgroup.zpowers a.val,Finset.mem_image.mpr ⟨a.val,a.property,rfl⟩⟩
    have hHa : Ha.val = Subgroup.zpowers a.val := rfl
    have hh := congrFun hab Ha
    by_cases heq : Subgroup.zpowers a.val = Subgroup.zpowers b.val
    · apply Subtype.ext
      have hh' := congrArg Subtype.val hh
      rw [he_apply a Ha hHa,he_apply b Ha (hHa.trans heq)] at hh'
      exact hh'
    · rw [he_none b Ha (by exact heq)] at hh
      have hh' := congrArg Subtype.val hh
      rw [he_apply a Ha hHa] at hh'
      have ha1 : a.val=1 := hh'
      let Hb : C := ⟨Subgroup.zpowers b.val,Finset.mem_image.mpr ⟨b.val,b.property,rfl⟩⟩
      have hHb : Hb.val = Subgroup.zpowers b.val := rfl
      have hhb := congrFun hab Hb
      rw [he_none a Hb (by exact Ne.symm heq)] at hhb
      have hh'' := congrArg Subtype.val hhb
      rw [he_apply b Hb hHb] at hh''
      apply Subtype.ext
      exact ha1.trans hh''
  have hKord : ∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1) := by
    intro x hx
    obtain ⟨hx2,hxn⟩ := Finset.mem_Icc.mp hx
    have hxpow := pow_orderOf_eq_one x
    have hh (H : C) : orderOf ((x H : H.val) : G) ∣ orderOf x := by
      apply orderOf_dvd_of_pow_eq_one
      exact congrArg Subtype.val (congrFun hxpow H)
    have hcoord (H : C) : ((x H : H.val) : G)=1 := by
      apply orderOf_eq_one_iff.mp
      have ho := hh H
      have hp : 0 < orderOf ((x H : H.val) : G) := Nat.pos_of_dvd_of_pos ho (by omega)
      have hle : orderOf ((x H : H.val) : G) ≤ n+1 :=
        (Nat.le_of_dvd (by omega) ho).trans hxn
      by_contra! h
      exact hord _ (Finset.mem_Icc.mpr ⟨by omega,hle⟩)
    have hx1 : x=1 := funext fun H => Subtype.ext (hcoord H)
    rw [hx1, orderOf_one] at hx2
    omega
  refine ⟨K, inferInstance, inferInstance, e,hinj,hKord,?_⟩
  intro a b i j hi hin hj hjn hab
  have heq : Subgroup.zpowers a.val = Subgroup.zpowers b.val := by
    rw [← zpowers_small hord (hA _ a.property) hi hin,
      ← zpowers_small hord (hA _ b.property) hj hjn,hab]
  funext H
  change (e a H)^i=(e b H)^j
  by_cases h : H.val = Subgroup.zpowers a.val
  · apply Subtype.ext
    change ((e a H : H.val) : G)^i=((e b H : H.val) : G)^j
    rw [he_apply a H h,he_apply b H (h.trans heq)]
    exact hab
  · rw [he_none a H h,he_none b H (by simpa only [←heq] using h),one_pow,one_pow]

private theorem finite_subset_numbering
    (hfin : ∀ (K : Type) [CommGroup K] [Finite K], ∀ (n : ℕ),
      (∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1)) → ∀ A : Finset K, A.card=n →
      ∃ a : Fin n → K, Function.Injective a ∧ Set.range a = (A : Set K) ∧
        Function.Injective (fun i : Fin n => a i^(i.val+1)))
    {G : Type} [Group G] (n : ℕ)
    (hord : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (A : Finset G)
    (hA : A.card=n) (hT : ∀ a∈A,orderOf a≠0) :
    ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
      Function.Injective (fun i : Fin n => a i^(i.val+1)) := by
  classical
  obtain ⟨K,cg,hf,e,he,hK,hcoll⟩ := finite_collision_model A n hord hT
  let _ : CommGroup K := cg
  let _ : Finite K := hf
  let B := A.attach.image e
  have hB : B.card=n := by simp [B,Finset.card_image_of_injective _ he,hA]
  obtain ⟨b,hb,hr,hpow⟩ := hfin K n hK B hB
  have hpre (i : Fin n) : ∃ a : A, e a=b i := by
    have hm : b i ∈ B := by
      change b i ∈ (B : Set K)
      rw [← hr]
      exact Set.mem_range_self i
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
    exact ⟨a,ha⟩
  choose a ha using hpre
  refine ⟨fun i => (a i).val,?_,?_,?_⟩
  · intro i j h
    apply hb
    rw [←ha i,←ha j,Subtype.ext h]
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (a i).property
    · intro hx
      let y : A := ⟨x,hx⟩
      have heB : e y ∈ B := Finset.mem_image.mpr ⟨y,Finset.mem_attach _ _,rfl⟩
      have heR : e y ∈ Set.range b := by rw [hr]; exact heB
      obtain ⟨i,hi⟩ := heR
      exact ⟨i,congrArg Subtype.val (he ((ha i).trans hi))⟩
  · intro i j h
    apply hpow
    change b i^(i.val+1)=b j^(j.val+1)
    rw [←ha i,←ha j]
    exact hcoll (a i) (a j) (i.val+1) (j.val+1)
      (by omega) (by omega) (by omega) (by omega) h

private theorem numbering_from_finite
    (hfin : ∀ (K : Type) [CommGroup K] [Finite K], ∀ (n : ℕ),
      (∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1)) → ∀ A : Finset K, A.card=n →
      ∃ a : Fin n → K, Function.Injective a ∧ Set.range a = (A : Set K) ∧
        Function.Injective (fun i : Fin n => a i^(i.val+1))) :
    ∀ n : ℕ, ∀ (G : Type) [Group G],
      (∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) → ∀ A : Finset G, A.card=n →
      ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
        Function.Injective (fun i : Fin n => a i^(i.val+1)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro G _ hord A hA
    exact finite_subset_numbering hfin 0 hord A hA (by simp [Finset.card_eq_zero.mp hA])
  | succ n ih =>
    intro G ginst hord A hA
    by_cases hT : ∀ a∈A, orderOf a≠0
    · exact finite_subset_numbering hfin (n+1) hord A hA hT
    push Not at hT
    obtain ⟨x,hx,hx0⟩ := hT
    obtain ⟨w,hwpos,hwcoll⟩ := infinite_weights G
    let W (a : G) : ℚ := if h : orderOf a=0 then w ⟨a,h⟩ else 0
    obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image A W ⟨x,hx⟩
    have hg0 : orderOf g=0 := by
      by_contra! hh
      have hm := hmax x hx
      have hp := hwpos ⟨x,hx0⟩
      simp only [W,dif_pos hx0,dif_neg hh] at hm
      linarith
    have hcard : (A.erase g).card=n := by rw [Finset.card_erase_of_mem hg,hA]; omega
    have hord' : ∀ a : G, orderOf a ∉ Finset.Icc 2 (n+1) := by
      intro a ha
      have hh := Finset.mem_Icc.mp ha
      exact hord a (Finset.mem_Icc.mpr ⟨hh.1,by omega⟩)
    obtain ⟨b,hb,hbr,hbp⟩ := ih G hord' (A.erase g) hcard
    have hbmem (i : Fin n) : b i ∈ A.erase g := by
      change b i ∈ (A.erase g : Set G)
      rw [←hbr]
      exact Set.mem_range_self i
    have hbg (i : Fin n) : b i≠g := Finset.ne_of_mem_erase (hbmem i)
    have hbcross (i : Fin n) : b i^(i.val+1) ≠ g^(n+1) := by
      intro hh
      have hz : orderOf (b i)=0 := by
        have hpow : orderOf (b i^(i.val+1))=0 := by
          rw [hh,orderOf_pow' _ (by omega : n+1≠0),hg0]
          simp
        by_contra! hne
        have hf : IsOfFinOrder (b i) := orderOf_pos_iff.mp (Nat.pos_of_ne_zero hne)
        have hp : 0 < orderOf (b i^(i.val+1)) := orderOf_pos_iff.mpr hf.pow
        omega
      have he := hwcoll ⟨b i,hz⟩ ⟨g,hg0⟩ (i.val+1) (n+1) (by omega) (by omega) hh
      have hm := hmax (b i) (Finset.mem_of_mem_erase (hbmem i))
      have hle : w ⟨b i,hz⟩ ≤ w ⟨g,hg0⟩ := by simpa only [W,dif_pos hz,dif_pos hg0] using hm
      have hlt : (i.val+1:ℚ) < (n+1:ℚ) := by exact_mod_cast (show i.val+1<n+1 by omega)
      have hwi := hwpos ⟨b i,hz⟩
      have hwg := hwpos ⟨g,hg0⟩
      push_cast at he
      have h1 := mul_le_mul_of_nonneg_left hle (show 0≤(i.val+1:ℚ) by positivity)
      have h2 := mul_lt_mul_of_pos_right hlt hwg
      linarith
    let a : Fin (n+1) → G := Fin.lastCases g b
    refine ⟨a,?_,?_,?_⟩
    · intro i j h
      revert h
      refine Fin.lastCases ?_ (fun x => ?_) i <;> refine Fin.lastCases ?_ (fun y => ?_) j <;> intro h
      · rfl
      · simp [a] at h
        exact (hbg y h.symm).elim
      · simp [a] at h
        exact (hbg x h).elim
      · simp [a] at h
        exact congrArg Fin.castSucc (hb h)
    · ext y
      constructor
      · rintro ⟨i,rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [a] using hg
        · simpa [a] using Finset.mem_of_mem_erase (hbmem j)
      · intro hy
        by_cases hy' : y=g
        · exact ⟨Fin.last n,by simp [a,hy']⟩
        · have hye : y ∈ A.erase g := Finset.mem_erase.mpr ⟨hy',hy⟩
          have heR : y ∈ Set.range b := by rw [hbr]; exact hye
          obtain ⟨i,hi⟩ := heR
          exact ⟨i.castSucc,by simpa [a] using hi⟩
    · intro i j h
      revert h
      refine Fin.lastCases ?_ (fun x => ?_) i <;> refine Fin.lastCases ?_ (fun y => ?_) j <;> intro h
      · rfl
      · simp [a] at h
        exact (hbcross y h.symm).elim
      · simp [a] at h
        exact (hbcross x h).elim
      · simp [a] at h
        exact congrArg Fin.castSucc (hbp h)

/-- Only finite cyclic groups remain in the one-cyclic-subgroup case. -/
def H1 : Prop := ∀ (K : Type) [CommGroup K] [Finite K], IsCyclic K → ∀ (n : ℕ),
    (∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1)) → ∀ A : Finset K, A.card=n →
    ∃ a : Fin n → K, Function.Injective a ∧ Set.range a = (A : Set K) ∧
      Function.Injective (fun i : Fin n => a i^(i.val+1))

/-- In the remaining case only finite noncyclic abelian groups are needed.
No orderability, infinite group, or noncommutative group input remains. -/
def H2 : Prop := ∀ (K : Type) [CommGroup K] [Finite K], ¬IsCyclic K → ∀ (n : ℕ),
    (∀ g : K, orderOf g ∉ Finset.Icc 2 (n+1)) → ∀ A : Finset K, A.card=n →
    ∃ a : Fin n → K, Function.Injective a ∧ Set.range a = (A : Set K) ∧
      Function.Injective (fun i : Fin n => a i^(i.val+1))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R1.H2 := by
  classical
  intro h1 h2 n _ G _ _ hord A hA
  apply numbering_from_finite _ n G hord A hA
  intro K _ _ m hK B hB
  by_cases hc : IsCyclic K
  · exact h1 K hc m hK B hB
  · exact h2 K hc m hK B hB

end OMA.R_arxiv_1811_10503_R1_H2_R1
