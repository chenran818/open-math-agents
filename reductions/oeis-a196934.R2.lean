import OMAStatements.S_oeis_a196934

-- Reduction oeis-a196934.R2 of A196934: a(n) is the first occurrence of n in sequence A078498.
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a196934_R2

-- Residual prime-centre classes: every small Goldbach partner already fails.
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2000000 < p → p % 6 = 1 →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 1000 → ¬ (2*p-q).Prime) →
    ∃ q : ℕ, q.Prime ∧ 1000 < q ∧ q < p ∧ (2*p-q).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2000000 < p → p % 6 = 5 →
    (∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ 1000 → ¬ (2*p-q).Prime) →
    ∃ q : ℕ, q.Prime ∧ 1000 < q ∧ q < p ∧ (2*p-q).Prime

open Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedBits :
  let repeatPrefix (d _k c:ℕ):ℕ := ((1 <<< (d*c))-1)/((1 <<< d)-1)

  let divisors (M:ℕ) : List ℕ :=
    (List.range 2048).filter (fun d=>decide (2 ≤ d ∧ d*d ≤ M))
  let compositeMask (M s:ℕ) : ℕ :=
    (divisors M).foldr (fun d acc =>
      ((repeatPrefix (s*d) 22 ((M-d*d)/d+1)) <<< (s*d*d)) ||| acc) 0
  let fastDiff (x y:ℕ) : ℕ := x ^^^ (x &&& y)
  let primeMask (M s:ℕ) : ℕ :=
    fastDiff ((repeatPrefix s 22 (M-1)) <<< (2*s)) (compositeMask M s)

  let clearLow (x k:ℕ):ℕ := (x >>> k) <<< k

  let smallQs : List ℕ :=
    let P := primeMask 1000 1
    (List.range 1001).filter (fun q=>decide (5 ≤ q) && P.testBit q)
  let coverage (B:ℕ):ℕ :=
    let S:=primeMask (2*B) 1
    smallQs.foldr (fun q acc=>((clearLow S (q+1)) <<< q) ||| acc) 0

  let centerMask (B:ℕ):ℕ := clearLow (primeMask B 2) 23
  fastDiff (centerMask 2000000) (coverage 2000000)=0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a196934.main := by
  intro h1 h2
  let repeatPrefix (d _k c:ℕ):ℕ := ((1 <<< (d*c))-1)/((1 <<< d)-1)

  have test_one (i:ℕ) : (1:ℕ).testBit i=true ↔ i=0 := by
    have h : (1:ℕ)=2^0 := by decide
    rw [h,Nat.testBit_two_pow]
    simp [eq_comm]

  have geom_bit (d c i:ℕ) (hd:0 < d) :
      (∑ j∈range c,(2^d:ℕ)^j).testBit i=true ↔ ∃ j < c,i=d*j := by
    induction c generalizing i with
    | zero => simp
    | succ c ih =>
      have htwo : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
      have he : ∑ j∈range (c+1),(2^d:ℕ)^j =
          ((∑ j∈range c,(2^d:ℕ)^j) <<< d)+1 := by
        rw [sum_range_succ',Nat.shiftLeft_eq]
        simp only [pow_succ,mul_sum,pow_zero]
        rw [sum_mul]
      rw [he,Nat.shiftLeft_add_eq_or_of_lt htwo,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ih,test_one]
      constructor
      · rintro (⟨h,j,hj,hij⟩|h)
        · refine ⟨j+1,by omega,?_⟩
          rw [Nat.mul_add,mul_one]
          omega
        · exact ⟨0,by omega,by simp [h]⟩
      · rintro ⟨j,hj,rfl⟩
        cases j with
        | zero => right;simp
        | succ j =>
          left
          refine ⟨?_,j,by omega,?_⟩
          · rw [Nat.mul_succ];omega
          · rw [Nat.mul_succ];omega

  have prefix_bit (d k c i:ℕ) (hd:0 < d) :
      (repeatPrefix d k c).testBit i=true ↔ ∃ j < c,i=d*j := by
    have htwo : 2 ≤ (2:ℕ)^d := by
      have := one_lt_pow₀ (a:=(2:ℕ)) (by decide) hd.ne'
      omega
    have he : repeatPrefix d k c = ∑ j∈range c,(2^d:ℕ)^j := by
      rw [Nat.geomSum_eq htwo]
      dsimp [repeatPrefix]
      simp [Nat.shiftLeft_eq,pow_mul]
    rw [he]
    exact geom_bit d c i hd

  have or_fold_bit (xs:List ℕ) (f:ℕ→ℕ) (i:ℕ) :
      (xs.foldr (fun x a=>f x ||| a) 0).testBit i=true ↔
        ∃ x∈xs,(f x).testBit i=true := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [Nat.testBit_or,ih]

  -- Prime d suffice: every composite n≥2 has its smallest prime factor ≤sqrt n.
  let divisors (M:ℕ) : List ℕ :=
    (List.range 2048).filter (fun d=>decide (2 ≤ d ∧ d*d ≤ M))
  let compositeMask (M s:ℕ) : ℕ :=
    (divisors M).foldr (fun d acc =>
      ((repeatPrefix (s*d) 22 ((M-d*d)/d+1)) <<< (s*d*d)) ||| acc) 0
  let fastDiff (x y:ℕ) : ℕ := x ^^^ (x &&& y)
  have fastDiff_bit (x y i:ℕ) : (fastDiff x y).testBit i = (x.testBit i && !y.testBit i) := by
    simp only [fastDiff,Nat.testBit_xor,Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> rfl

  let primeMask (M s:ℕ) : ℕ :=
    fastDiff ((repeatPrefix s 22 (M-1)) <<< (2*s)) (compositeMask M s)

  have mem_divisors (M d:ℕ) (hM:M < 2^22) : d∈divisors M ↔ 2 ≤ d ∧ d*d ≤ M := by
    simp only [divisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · exact fun h=>h.2
    · intro h
      refine ⟨?_,h⟩
      by_contra! hh
      have hsq := Nat.mul_le_mul hh hh
      norm_num at hsq hM
      omega

  have multiple_mask (M s d i:ℕ) (hs:0 < s) (hd:2 ≤ d) (hdd:d*d ≤ M) (hM:M < 2^22) :
      (((repeatPrefix (s*d) 22 ((M-d*d)/d+1)) <<< (s*d*d))).testBit (s*i)=true ↔
        d*d ≤ i ∧ i ≤ M ∧ d∣i := by
    have hdpos : 0 < d := by omega
    have hco : (M-d*d)/d+1 ≤ 2^22 := by
      have hle := Nat.div_le_self (M-d*d) d
      omega
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,prefix_bit _ 22 _ _ (Nat.mul_pos hs hdpos)]
    constructor
    · rintro ⟨hge,j,hj,hEq⟩
      have hge' : d*d ≤ i := by
        apply Nat.le_of_mul_le_mul_left ?_ hs
        simpa [Nat.mul_assoc] using hge
      have hprod : s*i=s*(d*d+d*j) := by
        rw [Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
        omega
      have hI := Nat.eq_of_mul_eq_mul_left hs hprod
      have hjle : j ≤ (M-d*d)/d := by omega
      have hmul : d*j ≤ M-d*d := by
        simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hdpos).mp hjle
      exact ⟨hge',by omega,⟨d+j,by rw [Nat.mul_add]; exact hI⟩⟩
    · rintro ⟨hle,hM',t,ht⟩
      have hdt : d ≤ t := by
        apply Nat.le_of_mul_le_mul_left ?_ hdpos
        rw [←ht];exact hle
      have hEq : i=d*d+d*(t-d) := by rw [Nat.mul_sub_left_distrib,←ht];omega
      have hmult : (t-d)*d ≤ M-d*d := by
        rw [Nat.mul_comm]
        omega
      have htdiv := (Nat.le_div_iff_mul_le hdpos).mpr hmult
      refine ⟨?_,t-d,by omega,?_⟩
      · rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left s hle
      · rw [hEq,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
        omega

  have composite_mask_bit (M s i:ℕ) (hs:0 < s) (hM:M < 2^22) :
      (compositeMask M s).testBit (s*i)=true ↔
         ∃ d:ℕ,2 ≤ d ∧ d*d ≤ i ∧ i ≤ M ∧ d∣i := by
    dsimp [compositeMask]
    rw [or_fold_bit]
    constructor
    · rintro ⟨d,hm,hbit⟩
      obtain ⟨hd,hdd⟩ := (mem_divisors M d hM).mp hm
      exact ⟨d,hd,(multiple_mask M s d i hs hd hdd hM).mp hbit⟩
    · rintro ⟨d,hd,hdd,hi,hdiv⟩
      have hdd' := hdd.trans hi
      exact ⟨d,(mem_divisors M d hM).mpr ⟨hd,hdd'⟩,
        (multiple_mask M s d i hs hd hdd' hM).mpr ⟨hdd,hi,hdiv⟩⟩

  have candidate_mask_bit (M s i:ℕ) (hs:0 < s) (hM:M < 2^22) (h2:2 ≤ M) :
      ((repeatPrefix s 22 (M-1)) <<< (2*s)).testBit (s*i)=true ↔ 2 ≤ i ∧ i ≤ M := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,prefix_bit _ 22 _ _ hs]
    constructor
    · rintro ⟨h,j,hj,he⟩
      have hh : s*(2+j)=s*i := by rw [Nat.mul_add,mul_comm s 2];omega
      have h' := Nat.eq_of_mul_eq_mul_left hs hh
      omega
    · rintro ⟨h,h'⟩
      refine ⟨?_,i-2,by omega,?_⟩
      · rw [mul_comm 2 s];exact Nat.mul_le_mul_left s h
      · rw [Nat.mul_sub_left_distrib,mul_comm s 2]

  have prime_mask_bit (M s i:ℕ) (hs:0 < s) (hM:M < 2^22) (h2:2 ≤ M) :
      (primeMask M s).testBit (s*i)=true ↔ i.Prime ∧ i ≤ M := by
    simp only [primeMask,fastDiff_bit,Bool.and_eq_true,candidate_mask_bit M s i hs hM h2]
    have hc := composite_mask_bit M s i hs hM
    constructor
    · rintro ⟨⟨hi,hb⟩,hcomp⟩
      refine ⟨?_,hb⟩
      by_contra hn
      have hp := Nat.minFac_prime (n:=i) (by omega)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hn
      have hbit := hc.mpr ⟨i.minFac,hp.two_le,by simpa [pow_two] using hsq,hb,Nat.minFac_dvd i⟩
      simp_all
    · rintro ⟨hp,hb⟩
      refine ⟨⟨hp.two_le,hb⟩,?_⟩
      by_contra! hh
      have hbit : (compositeMask M s).testBit (s*i)=true := by cases h:(compositeMask M s).testBit (s*i) <;> simp_all
      obtain ⟨d,hd,hdd,_,hdiv⟩ := hc.mp hbit
      have he := (hp.dvd_iff_eq (by omega : d ≠ 1)).mp hdiv
      have hd2 := hd
      subst i
      nlinarith


  let clearLow (x k:ℕ):ℕ := (x >>> k) <<< k

  have clearLow_bit (x k i:ℕ) :
      (clearLow x k).testBit i=true ↔ k ≤ i ∧ x.testBit i=true := by
    dsimp [clearLow]
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
    constructor
    · rintro ⟨h,hh⟩
      rw [show k+(i-k)=i by omega] at hh
      exact ⟨h,hh⟩
    · rintro ⟨h,hh⟩
      exact ⟨h,by simpa [show k+(i-k)=i by omega] using hh⟩

  let smallQs : List ℕ :=
    let P := primeMask 1000 1
    (List.range 1001).filter (fun q=>decide (5 ≤ q) && P.testBit q)
  have smallQs_sound (q:ℕ) (hq:q∈smallQs) : q.Prime ∧ 5 ≤ q ∧ q ≤ 1000 := by
    simp only [smallQs,List.mem_filter,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at hq
    have h := (prime_mask_bit 1000 1 q (by decide) (by decide) (by decide))
    simp only [one_mul] at h
    obtain ⟨hp,hB⟩ := h.mp hq.2.2
    exact ⟨hp,hq.2.1,hB⟩
  let coverage (B:ℕ):ℕ :=
    let S:=primeMask (2*B) 1
    smallQs.foldr (fun q acc=>((clearLow S (q+1)) <<< q) ||| acc) 0

  let centerMask (B:ℕ):ℕ := clearLow (primeMask B 2) 23
  have center_bit (B p:ℕ) (hB:2 ≤ B) (hmax:B < 2^22) :
      (centerMask B).testBit (2*p)=true ↔ p.Prime ∧ 11 < p ∧ p ≤ B := by
    dsimp [centerMask]
    rw [clearLow_bit,prime_mask_bit B 2 p (by decide) hmax hB]
    constructor
    · rintro ⟨h,hp,hb⟩; exact ⟨hp,by omega,hb⟩
    · rintro ⟨hp,h,hb⟩; exact ⟨by omega,hp,hb⟩

  have coverage_bit (B i:ℕ) (hB:2 ≤ B) (hmax:2*B < 2^22) :
      (coverage B).testBit i=true → ∃ q r:ℕ, q.Prime ∧ 5 ≤ q ∧ q ≤ 1000 ∧
         r.Prime ∧ q < r ∧ r ≤ 2*B ∧ q+r=i := by
    dsimp [coverage]
    rw [or_fold_bit]
    rintro ⟨q,hq,hbit⟩
    have hqP := smallQs_sound q hq
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,clearLow_bit] at hbit
    have hpr := (prime_mask_bit (2*B) 1 (i-q) (by decide) hmax (by omega))
    simp only [one_mul] at hpr
    obtain ⟨hr,hbr⟩ := hpr.mp hbit.2.2
    exact ⟨q,i-q,hqP.1,hqP.2.1,hqP.2.2,hr,by omega,hbr,by omega⟩

  have prime_mod_six (p:ℕ) (hp:p.Prime) (h5:5 ≤ p) : p%6=1 ∨ p%6=5 := by
    have h2 : p%2=1 := by rcases hp.eq_two_or_odd with h|h <;> omega
    have h3 : p%3 ≠ 0 := by
      intro h
      have hd := Nat.dvd_of_mod_eq_zero h
      have he := (hp.dvd_iff_eq (show 3 ≠ 1 by decide)).mp hd
      omega
    omega

  have goldbach_progression (p q r:ℕ) (hp:p.Prime) (hp11:11 < p)
      (hq:q.Prime) (hq5:5 ≤ q) (hr:r.Prime) (hqr:q < r) (he:q+r=2*p) :
      ∃ k:ℕ, 0 < k ∧ (p-6*k).Prime ∧ (p+6*k).Prime := by
    have hq_lt : q < p := by omega
    have hr_gt : p < r := by omega
    have hpp := prime_mod_six p hp (by omega)
    have hqq := prime_mod_six q hq hq5
    have hrr := prime_mod_six r hr (by omega)
    have hmod : p%6=q%6 := by omega
    let k:=(p-q)/6
    have hstep : 6*k=p-q := by dsimp [k];omega
    have hk : 0 < k := by omega
    refine ⟨k,hk,?_,?_⟩
    · rwa [show p-6*k=q by omega]
    · rwa [show p+6*k=r by omega]

  have certify_prefix (B:ℕ) (hB:2 ≤ B) (hmax:2*B < 2^22)
      (hbits:fastDiff (centerMask B) (coverage B)=0) :
      ∀ p:ℕ, p.Prime → 11 < p → p ≤ B →
        ∃ k:ℕ, 0 < k ∧ (p-6*k).Prime ∧ (p+6*k).Prime := by
    intro p hp hp11 hpB
    have hc := (center_bit B p hB (by omega)).mpr ⟨hp,hp11,hpB⟩
    have hm := congrArg (fun n=>n.testBit (2*p)) hbits
    simp only [fastDiff_bit,hc,Bool.true_and,Nat.zero_testBit] at hm
    have hcov : (coverage B).testBit (2*p)=true := by cases h:(coverage B).testBit (2*p) <;> simp_all
    obtain ⟨q,r,hq,hq5,_,hr,hqr,_,he⟩ := coverage_bit B (2*p) hB hmax hcov
    exact goldbach_progression p q r hp hp11 hq hq5 hr hqr he

  have hcert : fastDiff (centerMask 2000000) (coverage 2000000)=0  := checkedBits
  intro p hp hp11
  by_cases hpB : p ≤ 2000000
  · exact certify_prefix 2000000 (by decide) (by decide) hcert p hp hp11 hpB
  by_cases hsmall : ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q≤1000 ∧ (2*p-q).Prime
  · obtain ⟨q,hq,hq5,hqB,hr⟩ := hsmall
    exact goldbach_progression p q (2*p-q) hp hp11 hq hq5 hr (by omega) (by omega)
  have hno : ∀ q : ℕ, q.Prime → 5≤q → q≤1000 → ¬(2*p-q).Prime := by
    intro q hq hq5 hqB hr
    exact hsmall ⟨q,hq,hq5,hqB,hr⟩
  have hres : ∃ q : ℕ, q.Prime ∧ 1000 < q ∧ q < p ∧ (2*p-q).Prime := by
    rcases prime_mod_six p hp (by omega) with hm|hm
    · exact h1 p hp (by omega) hm hno
    · exact h2 p hp (by omega) hm hno
  obtain ⟨q,hq,hqB,hqp,hr⟩ := hres
  exact goldbach_progression p q (2*p-q) hp hp11 hq (by omega) hr (by omega) (by omega)

end OMA.R_oeis_a196934_R2
