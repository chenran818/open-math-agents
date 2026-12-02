import OMAReductions.R_Emirp_infinitude_question_R1_H1_R1
import Mathlib

/-!
Use exact finite inclusion-exclusion on the prime divisors at most the
cube root of the decimal block endpoint. Reversal preserves divisibility
by 3 and 11 (since 10^2=1 modulo these primes), and the leading digit
condition removes 2 and 5. Thus the correct main density product excludes
all four of these primes. The explicit small-modulus distribution range
D^2000 <= X is deliberately well below the level in Dartyge–Rivat–
Swaenepoel, arXiv:2506.21642 (the terminal-digit-restricted version is
still an input). The large-modulus SIGNED remainder is the new,
much harder estimate; the published theorem does not give it.
The decimal digit length calculation follows @galkatz373, PR #128555.
-/
namespace OMA.R_Emirp_infinitude_question_R1_H1_R1_H1_R1
open Finset

lemma digitsLen {k p : ℕ} (hl : 10^k≤p) (hh : p<10^(k+1)) :
    (Nat.digits 10 p).length=k+1 := by
  have hp0 : p≠0 := by
    have hpos : 0<10^k := by positivity
    omega
  have h1 := Nat.length_digits (b:=10) (n:=p) (by decide) hp0
  have hlog : Nat.log 10 p=k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hp0).mpr hh)
    · exact (Nat.le_log_iff_pow_le (by decide) hp0).mpr hl
  omega

lemma rev_mod10 {k p : ℕ} (hl : 10^k≤p) (hh : p<10^(k+1)) :
    Emirp.reverse10 p%10=p/10^k := by
  have hlen := digitsLen hl hh
  have hlead : p/10^k<10 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    simpa [pow_succ'] using hh
  rw [Emirp.reverse10,Nat.ofDigits_mod_eq_head!,List.head!_eq_head?_getD,List.head?_reverse,
      List.getLast?_eq_getElem?,hlen,Nat.add_sub_cancel,← List.getD_eq_getElem?_getD]
  change (Nat.digits 10 p).getD k 0 % 10 = _
  rw [Nat.getD_digits p k (by decide),Nat.mod_mod,Nat.mod_eq_of_lt hlead]

lemma reverse_mod {q : ℕ} (hq : (10:ℕ)^2 ≡ 1 [MOD q]) (l : List ℕ) :
    10^l.length * Nat.ofDigits 10 l.reverse ≡ 10*Nat.ofDigits 10 l [MOD q] := by
  induction l with
  | nil => simp [Nat.ofDigits,Nat.ModEq]
  | cons d l ih =>
    have hp : (10:ℕ)^(2*l.length) ≡ 1 [MOD q] := by
      rw [pow_mul]
      simpa using hq.pow l.length
    rw [List.length_cons,Nat.ofDigits_reverse_cons,Nat.ofDigits]
    calc
      10^(l.length+1)*(Nat.ofDigits 10 l.reverse+10^l.length*d)
          = 10*(10^l.length*Nat.ofDigits 10 l.reverse)+10*(10^(2*l.length))*d := by
            rw [pow_succ,show (10:ℕ)^(2*l.length)=10^l.length*10^l.length by rw [two_mul,pow_add]]
            ring
      _ ≡ 10*(10*Nat.ofDigits 10 l)+10*1*d [MOD q] :=
        (ih.mul_left 10).add ((hp.mul_left 10).mul_right d)
      _ ≡ 10*(d+10*Nat.ofDigits 10 l) [MOD q] := by
        rw [show 10*(d+10*Nat.ofDigits 10 l)=10*(10*Nat.ofDigits 10 l)+10*1*d by ring]

lemma rev_dvd_imp {q p : ℕ} (hq : q.Prime) (hq10 : ¬q∣10)
    (hqm : (10:ℕ)^2 ≡ 1 [MOD q]) (h : q∣Emirp.reverse10 p) : q∣p := by
  have hmod := reverse_mod hqm (Nat.digits 10 p)
  rw [Nat.ofDigits_digits] at hmod
  have hd : q∣10^(Nat.digits 10 p).length*Emirp.reverse10 p := dvd_mul_of_dvd_right h _
  have hzero : 10*p ≡ 0 [MOD q] := hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact (hq.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hzero)).resolve_left hq10

lemma local_conditions {k p : ℕ} (hk : 2≤k) (hl : 10^k≤p) (hh : p<10^(k+1))
    (hp : p.Prime) (hhead : p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) :
    1<Emirp.reverse10 p ∧ ¬2∣Emirp.reverse10 p ∧ ¬3∣Emirp.reverse10 p ∧ ¬5∣Emirp.reverse10 p ∧ ¬11∣Emirp.reverse10 p := by
  have hp100 : 100≤p := (Nat.pow_le_pow_right (by decide : 0<10) hk).trans hl
  have hd (q : ℕ) (hq : q.Prime) (hqs : q<100) : ¬q∣p := by
    intro h
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    omega
  have hr := rev_mod10 hl hh
  have h2 : ¬2∣Emirp.reverse10 p := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h5 : ¬5∣Emirp.reverse10 p := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h3 : ¬3∣Emirp.reverse10 p := fun h =>
    hd 3 (by decide) (by decide) (rev_dvd_imp (by decide) (by decide) (by decide) h)
  have h11 : ¬11∣Emirp.reverse10 p := fun h =>
    hd 11 (by decide) (by decide) (rev_dvd_imp (by decide) (by decide) (by decide) h)
  have hlast : p%10≠0 := by
    have h := hd 2 (by decide) (by decide)
    rw [Nat.dvd_iff_mod_eq_zero] at h
    omega
  have hlen := digitsLen hl hh
  have hdigs := Nat.digits_def' (by decide : 1<10) (by omega : 0<p)
  have htail : (Nat.digits 10 (p/10)).length=k := by rw [hdigs] at hlen; simp at hlen; omega
  have hrev : 10^k≤Emirp.reverse10 p := by
    rw [Emirp.reverse10,hdigs,Nat.ofDigits_reverse_cons,htail]
    calc
      _ ≤ 10^k*(p%10) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  exact ⟨by omega,h2,h3,h5,h11⟩

lemma prime_prod_dvd (s : Finset ℕ) (hp : ∀ q∈s,q.Prime) (m : ℕ) :
    (∏ q∈s,q)∣m ↔ ∀ q∈s,q∣m := by
  constructor
  · intro h q hq
    exact (dvd_prod_of_mem id hq).trans h
  · intro h
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s hqs ih =>
      have hq : q.Prime := hp q (mem_insert_self _ _)
      have hs (r : ℕ) (hr : r∈s) : r.Prime := hp r (mem_insert_of_mem hr)
      have hco : q.Coprime (∏ r∈s,r) := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes hq (hs r hr)).mpr (fun h => hqs (h.symm ▸ hr))
      rw [prod_insert hqs]
      exact hco.mul_dvd_of_dvd_of_dvd (h q (mem_insert_self _ _))
        (ih hs fun r hr => h r (mem_insert_of_mem hr))

lemma count_expansion (A P : Finset ℕ) (f : ℕ→ℕ) (hp : ∀ q∈P,q.Prime) :
    ((A.filter fun p => ∀ q∈P, ¬q∣f p).card:ℚ) =
      ∑ s∈P.powerset,(-1:ℚ)^s.card * ((A.filter fun p => (∏ q∈s,q)∣f p).card:ℚ) := by
  classical
  calc
    _ = ∑ p∈A, (if ∀ q∈P, ¬q∣f p then (1:ℚ) else 0) := (sum_boole _ _).symm
    _ = ∑ p∈A, ∏ q∈P, (1-(if q∣f p then (1:ℚ) else 0)) := by
      apply sum_congr rfl
      intro p _
      by_cases h : ∀ q∈P, ¬q∣f p
      · rw [if_pos h]
        symm
        exact prod_eq_one fun q hq => by simp [h q hq]
      · push Not at h
        obtain ⟨q,hq,hd⟩ := h
        rw [if_neg (fun h => h q hq hd)]
        symm
        exact prod_eq_zero hq (by simp [hd])
    _ = ∑ p∈A,∑ s∈P.powerset,(-1:ℚ)^s.card * (if (∏ q∈s,q)∣f p then 1 else 0) := by
      apply sum_congr rfl
      intro p _
      rw [Finset.prod_sub (fun _ => (1:ℚ)) (fun q => if q∣f p then 1 else 0)]
      apply sum_congr rfl
      intro s hs
      rw [prod_const_one,mul_one,prod_ite_zero,prod_const_one]
      simp only [prime_prod_dvd s (fun q hq=>hp q (mem_powerset.mp hs hq))]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [← mul_sum,sum_boole]

lemma model_expansion (A P : Finset ℕ) :
    (A.card:ℚ)*∏ q∈P,(1-(1:ℚ)/q) =
      ∑ s∈P.powerset,(-1:ℚ)^s.card * ((A.card:ℚ)/((∏ q∈s,q):ℕ)) := by
  classical
  rw [Finset.prod_sub (fun _ : ℕ => (1:ℚ)) (fun q : ℕ => (1:ℚ)/q),mul_sum]
  apply sum_congr rfl
  intro s hs
  simp only [prod_const_one,mul_one,Nat.cast_prod,div_eq_mul_inv,← prod_inv_distrib]
  ring

lemma rough_criterion (X m : ℕ) (hm : 1 < m)
    (h2 : ¬2∣m) (h3 : ¬3∣m) (h5 : ¬5∣m) (h11 : ¬11∣m) :
    X < m.minFac^3 ↔
      ∀ q∈(range (X+1)).filter (fun q=>q.Prime ∧ 7≤q ∧ q≠11 ∧ q^3≤X), ¬q∣m := by
  constructor
  · intro h q hq hd
    obtain ⟨_,hp,hq7,_,hpow⟩ := mem_filter.mp hq
    have hle := Nat.minFac_le_of_dvd (by omega : 2≤q) hd
    exact (not_le_of_gt h) ((Nat.pow_le_pow_left hle 3).trans hpow)
  · intro h
    by_contra! hmin
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q∣m := Nat.minFac_dvd m
    have hq7 : 7≤q := by
      have hsmall : ∀ t<7, Nat.Prime t → t=2 ∨ t=3 ∨ t=5 := by
        intro t ht hp
        interval_cases t <;> norm_num at *
      by_contra! hh
      rcases hsmall q hh hq with hh'|hh'|hh'
      · exact h2 (hh' ▸ hqd)
      · exact h3 (hh' ▸ hqd)
      · exact h5 (hh' ▸ hqd)
    have hq11 : q≠11 := fun he => h11 (he ▸ hqd)
    have hqX : q≤X := (Nat.le_pow (by decide : 0<3)).trans hmin
    exact h q (mem_filter.mpr ⟨mem_range.mpr (by omega),hq,hq7,hq11,hmin⟩) hqd

lemma small_error_lower (S : Finset (Finset ℕ)) (r : Finset ℕ→ℚ) (T : ℚ)
    (h : ∑ s∈S,|r s| ≤ T) :
    -T ≤ ∑ s∈S,(-1:ℚ)^s.card*r s := by
  have hbound : -(∑ s∈S,|r s|)≤∑ s∈S,(-1:ℚ)^s.card*r s := by
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro s hs
    have h := neg_abs_le ((-1:ℚ)^s.card*r s)
    simpa only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] using h
  linarith

/-- Explicit local density main term with slack above the requested constant. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10^(k+1)
    let A := (Ico (10^k) X).filter fun p =>
      p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧ p/10^k < p%10
    let P := (range (X+1)).filter fun q => q.Prime ∧ 7≤q ∧ q≠11 ∧ q^3≤X
    19*(X:ℚ)/(100*((k+1:ℕ):ℚ)^2) ≤ (A.card:ℚ)*∏ q∈P,(1-(1:ℚ)/q)

/-- Absolute errors for small squarefree moduli. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10^(k+1)
    let A := (Ico (10^k) X).filter fun p =>
      p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧ p/10^k < p%10
    let P := (range (X+1)).filter fun q => q.Prime ∧ 7≤q ∧ q≠11 ∧ q^3≤X
    let D := fun s : Finset ℕ => ∏ q∈s,q
    let R := fun s : Finset ℕ =>
      ((A.filter fun p => D s ∣ Emirp.reverse10 p).card:ℚ) - (A.card:ℚ)/(D s:ℚ)
    ∑ s∈P.powerset with (D s)^2000≤X, |R s| ≤ (X:ℚ)/(100*((k+1:ℕ):ℚ)^2)

/-- The remaining signed error, not the sum of its absolute values. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10^(k+1)
    let A := (Ico (10^k) X).filter fun p =>
      p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧ p/10^k < p%10
    let P := (range (X+1)).filter fun q => q.Prime ∧ 7≤q ∧ q≠11 ∧ q^3≤X
    let D := fun s : Finset ℕ => ∏ q∈s,q
    let R := fun s : Finset ℕ =>
      ((A.filter fun p => D s ∣ Emirp.reverse10 p).card:ℚ) - (A.card:ℚ)/(D s:ℚ)
    (-((X:ℚ)/(100*((k+1:ℕ):ℚ)^2))) ≤
      ∑ s∈P.powerset with X < (D s)^2000,(-1:ℚ)^s.card*R s

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_Emirp_infinitude_question_R1_H1_R1.H1 := by
  rintro ⟨K1,h1⟩ ⟨K2,h2⟩ ⟨K3,h3⟩
  refine ⟨max 2 (max K1 (max K2 K3)),fun k hk => ?_⟩
  have hk2 : 2≤k := (le_max_left _ _).trans hk
  have hK1 : K1≤k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hK2 : K2≤k := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  have hK3 : K3≤k := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  let X := 10^(k+1)
  let A := (Ico (10^k) X).filter fun p =>
    p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧ p/10^k < p%10
  let P := (range (X+1)).filter fun q => q.Prime ∧ 7≤q ∧ q≠11 ∧ q^3≤X
  let D := fun s : Finset ℕ => ∏ q∈s,q
  let R := fun s : Finset ℕ =>
    ((A.filter fun p => D s ∣ Emirp.reverse10 p).card:ℚ) - (A.card:ℚ)/(D s:ℚ)
  let T : ℚ := (X:ℚ)/(100*((k+1:ℕ):ℚ)^2)
  let S := A.filter fun p => X < (Emirp.reverse10 p).minFac^3
  have hT : 0≤T := by dsimp [T]; positivity
  have hmain : 19*T ≤ (A.card:ℚ)*∏ q∈P,(1-(1:ℚ)/q) := by
    have hh := h1 k hK1
    change 19*(X:ℚ)/(100*((k+1:ℕ):ℚ)^2) ≤ _ at hh
    convert hh using 1
    dsimp [T]
    ring
  have hsmall : ∑ s∈P.powerset with (D s)^2000≤X, |R s| ≤ T := h2 k hK2
  have hlarge : -T ≤ ∑ s∈P.powerset with X < (D s)^2000,(-1:ℚ)^s.card*R s := by
    exact h3 k hK3
  have hEq : S = A.filter fun p => ∀ q∈P, ¬q∣Emirp.reverse10 p := by
    apply filter_congr
    intro p hp
    obtain ⟨hi,hprime,hhead,_⟩ := mem_filter.mp hp
    obtain ⟨hl,hh⟩ := mem_Ico.mp hi
    obtain ⟨hm,hn2,hn3,hn5,hn11⟩ := local_conditions hk2 hl hh hprime hhead
    exact rough_criterion X (Emirp.reverse10 p) hm hn2 hn3 hn5 hn11
  have hcount : (S.card:ℚ) = ∑ s∈P.powerset,(-1:ℚ)^s.card *
      ((A.filter fun p => D s ∣ Emirp.reverse10 p).card:ℚ) := by
    rw [hEq]
    exact count_expansion A P Emirp.reverse10 (fun q hq => (mem_filter.mp hq).2.1)
  have hmodel := model_expansion A P
  have hdiff : (S.card:ℚ) - (A.card:ℚ)*∏ q∈P,(1-(1:ℚ)/q) =
      ∑ s∈P.powerset,(-1:ℚ)^s.card*R s := by
    rw [hcount,hmodel,←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    dsimp [R,D]
    ring
  have hsplit := sum_filter_add_sum_filter_not P.powerset (fun s => (D s)^2000≤X)
    (fun s => (-1:ℚ)^s.card*R s)
  simp only [not_le] at hsplit
  have hsl := small_error_lower (P.powerset.filter fun s => (D s)^2000≤X) R T hsmall
  have hresult : 17*T ≤ (S.card:ℚ) := by linarith
  have hnat : ((X/(6*(k+1)^2):ℕ):ℚ) ≤ (S.card:ℚ) := calc
    _ ≤ (X:ℚ)/((6*(k+1)^2:ℕ):ℚ) := Nat.cast_div_le
    _ = (100/6:ℚ)*T := by push_cast; dsimp [T]; push_cast; field_simp <;> ring
    _ ≤ 17*T := by linarith
    _ ≤ _ := hresult
  change X/(6*(k+1)^2) ≤ ((Ico (10^k) X).filter fun p =>
      p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧
      p/10^k < p%10 ∧ X < (Emirp.reverse10 p).minFac^3).card
  have hS : S = ((Ico (10^k) X).filter fun p =>
      p.Prime ∧ (p/10^k=1 ∨ p/10^k=3 ∨ p/10^k=7 ∨ p/10^k=9) ∧
      p/10^k < p%10 ∧ X < (Emirp.reverse10 p).minFac^3) := by
    ext p
    simp only [S,A,mem_filter,and_assoc]
  rw [←hS]
  exact_mod_cast hnat

end OMA.R_Emirp_infinitude_question_R1_H1_R1_H1_R1
