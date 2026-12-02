import OMAStatements.S_oeis_a232502

-- Reduction oeis-a232502.R1 of A232502: Number of ways to write n = k + m (0 < k < m) with 2*prime(m) - prime(k) prime.
-- Credit: @chenran818
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a232502_R1

open OMA.S_oeis_a232502
open Finset

-- In the tail, only indices with fewer than two small minus witnesses remain.
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ k l : ℕ, k ≤ 64 → l ≤ 64 →
      (0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime) →
      (0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime) → k=l) →
    ∃ k l : ℕ, k ≠ l ∧
      (0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime) ∧
      (0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime)

-- Independent plus tail, excluding every n with a small plus witness.
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, 0 < k → k ≤ 64 → 2*k < n → ¬(2*prime (n-k)+prime k).Prime) →
    ∃ k : ℕ, 0 < k ∧ 2*k < n ∧ (2*prime (n-k)+prime k).Prime

open Function

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedMinus :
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

  let primeList (M:ℕ):List ℕ :=
    let P:=primeMask M 1
    (List.range (M+1)).filter fun q => P.testBit q

  let indexMask (L:List ℕ) (f:ℕ→Bool):ℕ :=
    L.foldr (fun x acc => (acc <<< 1) ||| (if f x then 1 else 0)) 0

  let maskFor (L:List ℕ) (P:ℕ) (plus:Bool) (k:ℕ):ℕ :=
    let q:=L.getD (k-1) 0
    let A:=indexMask L (fun p => P.testBit (if plus then 2*p+q else 2*p-q))
    (clearLow A k) <<< (k+1)

  let mergeTwice (L:List ℕ) (f:ℕ→ℕ):ℕ×ℕ :=
    L.foldr (fun k acc => (f k ||| acc.1, acc.2 ||| (f k &&& acc.1))) (0,0)
  let idxChoices (K:ℕ) : List ℕ := (List.range K).map Nat.succ
  let minusTwice (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P false)).2
  let plusOnce (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P true)).1
  let wanted (lo hi:ℕ):ℕ := ((1 <<< (hi+1-lo))-1) <<< lo
  let smallA (n:ℕ):ℕ :=
    let L:=primeList 200
    let P:=primeMask 600 1
    ((Finset.Ioo 0 n).filter fun k =>
      2*k < n ∧ P.testBit (2*L.getD (n-k-1) 0 - L.getD (k-1) 0)=true).card

  let singletonList : Finset ℕ := {5,6,7,9,11,14,17,21,34,43}
  64 ≤ (primeList 8000).length ∧ fastDiff (wanted 44 1000) (minusTwice 8000 64)=0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedPlus :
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

  let primeList (M:ℕ):List ℕ :=
    let P:=primeMask M 1
    (List.range (M+1)).filter fun q => P.testBit q

  let indexMask (L:List ℕ) (f:ℕ→Bool):ℕ :=
    L.foldr (fun x acc => (acc <<< 1) ||| (if f x then 1 else 0)) 0

  let maskFor (L:List ℕ) (P:ℕ) (plus:Bool) (k:ℕ):ℕ :=
    let q:=L.getD (k-1) 0
    let A:=indexMask L (fun p => P.testBit (if plus then 2*p+q else 2*p-q))
    (clearLow A k) <<< (k+1)

  let mergeTwice (L:List ℕ) (f:ℕ→ℕ):ℕ×ℕ :=
    L.foldr (fun k acc => (f k ||| acc.1, acc.2 ||| (f k &&& acc.1))) (0,0)
  let idxChoices (K:ℕ) : List ℕ := (List.range K).map Nat.succ
  let minusTwice (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P false)).2
  let plusOnce (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P true)).1
  let wanted (lo hi:ℕ):ℕ := ((1 <<< (hi+1-lo))-1) <<< lo
  let smallA (n:ℕ):ℕ :=
    let L:=primeList 200
    let P:=primeMask 600 1
    ((Finset.Ioo 0 n).filter fun k =>
      2*k < n ∧ P.testBit (2*L.getD (n-k-1) 0 - L.getD (k-1) 0)=true).card

  let singletonList : Finset ℕ := {5,6,7,9,11,14,17,21,34,43}
  fastDiff (wanted 5 1000) (plusOnce 8000 64)=0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSmall :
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

  let primeList (M:ℕ):List ℕ :=
    let P:=primeMask M 1
    (List.range (M+1)).filter fun q => P.testBit q

  let indexMask (L:List ℕ) (f:ℕ→Bool):ℕ :=
    L.foldr (fun x acc => (acc <<< 1) ||| (if f x then 1 else 0)) 0

  let maskFor (L:List ℕ) (P:ℕ) (plus:Bool) (k:ℕ):ℕ :=
    let q:=L.getD (k-1) 0
    let A:=indexMask L (fun p => P.testBit (if plus then 2*p+q else 2*p-q))
    (clearLow A k) <<< (k+1)

  let mergeTwice (L:List ℕ) (f:ℕ→ℕ):ℕ×ℕ :=
    L.foldr (fun k acc => (f k ||| acc.1, acc.2 ||| (f k &&& acc.1))) (0,0)
  let idxChoices (K:ℕ) : List ℕ := (List.range K).map Nat.succ
  let minusTwice (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P false)).2
  let plusOnce (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P true)).1
  let wanted (lo hi:ℕ):ℕ := ((1 <<< (hi+1-lo))-1) <<< lo
  let smallA (n:ℕ):ℕ :=
    let L:=primeList 200
    let P:=primeMask 600 1
    ((Finset.Ioo 0 n).filter fun k =>
      2*k < n ∧ P.testBit (2*L.getD (n-k-1) 0 - L.getD (k-1) 0)=true).card

  let singletonList : Finset ℕ := {5,6,7,9,11,14,17,21,34,43}
  43 ≤ (primeList 200).length ∧ (∀ n:Fin 44, (4 < n.val→0 < smallA n.val) ∧ (1 ≤ n.val→(smallA n.val=1 ↔ n.val∈singletonList))) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232502.main := by
  intro h1 h2

  -- The geometric-series quotient has the same bits as the repeated mask.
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


  let primeList (M:ℕ):List ℕ :=
    let P:=primeMask M 1
    (List.range (M+1)).filter fun q => P.testBit q

  have primeList_mem (M q:ℕ) (hM:M < 2^22) (h2:2 ≤ M) :
      q∈primeList M ↔ q.Prime ∧ q ≤ M := by
    simp only [primeList,List.mem_filter,List.mem_range]
    have h := prime_mask_bit M 1 q (by decide) hM h2
    simp only [one_mul] at h
    rw [h]
    constructor
    · rintro ⟨_,hp,hb⟩; exact ⟨hp,hb⟩
    · rintro ⟨hp,hb⟩; exact ⟨by omega,hp,hb⟩

  have primeList_sorted (M:ℕ) : (primeList M).Pairwise (· < ·) := by
    dsimp [primeList]
    exact List.Pairwise.filter _ List.pairwise_lt_range

  have nth_primeList (M:ℕ) (hM:M < 2^22) (h2:2 ≤ M) (j:ℕ) (hj:j < (primeList M).length) :
      Nat.nth Nat.Prime j = (primeList M).getD j 0 := by
    let L:=primeList M
    have hs : L.Pairwise (· < ·) := primeList_sorted M
    change j < L.length at hj
    change Nat.nth Nat.Prime j = L.getD j 0
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hv := (primeList_mem M (L.getD j 0) hM h2).mp (by
        rw [List.getD_eq_getElem _ _ hj]
        exact List.getElem_mem hj)
      have hs' : ∀ i < j, L.getD i 0 < L.getD j 0 := by
        intro i hi
        rw [List.getD_eq_getElem _ _ (by omega : i < L.length),List.getD_eq_getElem _ _ hj]
        exact List.pairwise_iff_getElem.mp hs i j (by omega) hj hi
      have hleast := Nat.isLeast_nth_of_infinite Nat.infinite_setOf_prime j
      have hm : L.getD j 0 ∈ {i | i.Prime ∧ ∀ k < j,Nat.nth Nat.Prime k < i} := by
        refine ⟨hv.1,?_⟩
        intro k hk
        rw [ih k hk (by omega)]
        exact hs' k hk
      refine le_antisymm (hleast.2 hm) ?_
      by_contra! h
      have hx := hleast.1
      have hxM : Nat.nth Nat.Prime j ≤ M := le_trans h.le hv.2
      have hxL : Nat.nth Nat.Prime j∈L := (primeList_mem M _ hM h2).mpr ⟨hx.1,hxM⟩
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hxL
      have he' : L.getD i 0=Nat.nth Nat.Prime j := by rw [List.getD_eq_getElem _ _ hi]; exact he
      have hij : i < j := by
        by_contra! hn
        rcases lt_or_eq_of_le hn with hn|hn
        · have hh : L.getD j 0 < L.getD i 0 := by
            rw [List.getD_eq_getElem L 0 hj,List.getD_eq_getElem L 0 hi]
            exact List.pairwise_iff_getElem.mp hs j i hj hi hn
          rw [he'] at hh
          omega
        · subst i
          omega
      have hh := hx.2 i hij
      rw [ih i hij hi,he'] at hh
      exact (lt_irrefl _ hh)

  have prime_eq_list (M n:ℕ) (hM:M < 2^22) (h2:2 ≤ M) (hn:0 < n) (hB:n ≤ (primeList M).length) :
      prime n=(primeList M).getD (n-1) 0 := by
    exact nth_primeList M hM h2 _ (by omega)

  let indexMask (L:List ℕ) (f:ℕ→Bool):ℕ :=
    L.foldr (fun x acc => (acc <<< 1) ||| (if f x then 1 else 0)) 0

  have index_mask_bit (L:List ℕ) (f:ℕ→Bool) (i:ℕ) :
      (indexMask L f).testBit i=true ↔ i < L.length ∧ f (L.getD i 0)=true := by
    induction L generalizing i with
    | nil => simp [indexMask]
    | cons x xs ih =>
      cases i with
      | zero =>
        simp [indexMask,Nat.testBit_or,Nat.testBit_shiftLeft,List.getD_cons_zero,
          show (0:ℕ) < 1 by decide,test_one]
        cases f x <;> decide
      | succ i =>
        simp only [indexMask,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
          Nat.add_sub_cancel,show 1 ≤ i+1 by omega,decide_true,Bool.true_and,
          List.length_cons,Nat.succ_lt_succ_iff,List.getD_cons_succ]
        change ((indexMask xs f).testBit i || (if f x then 1 else 0).testBit (i+1))=true ↔ _
        rw [Bool.or_eq_true,ih i]
        by_cases hf:f x
        · simp [hf,test_one]
        · simp [hf]

  let maskFor (L:List ℕ) (P:ℕ) (plus:Bool) (k:ℕ):ℕ :=
    let q:=L.getD (k-1) 0
    let A:=indexMask L (fun p => P.testBit (if plus then 2*p+q else 2*p-q))
    (clearLow A k) <<< (k+1)

  have maskFor_sound (M n k:ℕ) (hM:3*M < 2^22) (hM2:2 ≤ M)
      (hk:0 < k) (hkL:k ≤ (primeList M).length) (plus:Bool)
      (hb:(maskFor (primeList M) (primeMask (3*M) 1) plus k).testBit n=true) :
      0 < k ∧ 2*k < n ∧ (if plus then 2*prime (n-k)+prime k else 2*prime (n-k)-prime k).Prime := by
    dsimp [maskFor] at hb
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,clearLow_bit,index_mask_bit] at hb
    obtain ⟨hge,hgt,hList,hprime⟩ := hb
    have hm : 0 < n-k := by omega
    have hmL : n-k ≤ (primeList M).length := by omega
    have he : n-(k+1)=n-k-1 := by omega
    rw [he,←prime_eq_list M (n-k) (by omega) hM2 hm hmL,
      ←prime_eq_list M k (by omega) hM2 hk hkL] at hprime
    have hp := prime_mask_bit (3*M) 1 (if plus then 2*prime (n-k)+prime k else 2*prime (n-k)-prime k) (by decide) hM (by omega)
    simp only [one_mul] at hp
    exact ⟨hk,by omega,(hp.mp hprime).1⟩

  let mergeTwice (L:List ℕ) (f:ℕ→ℕ):ℕ×ℕ :=
    L.foldr (fun k acc => (f k ||| acc.1, acc.2 ||| (f k &&& acc.1))) (0,0)
  have merge_one (L:List ℕ) (f:ℕ→ℕ) (i:ℕ) :
      (mergeTwice L f).1.testBit i=true ↔ ∃ k∈L,(f k).testBit i=true := by
    induction L with
    | nil => simp [mergeTwice]
    | cons k L ih =>
      change (f k ||| (mergeTwice L f).1).testBit i=true ↔ _
      simp [Nat.testBit_or,ih]

  have merge_two (L:List ℕ) (f:ℕ→ℕ) (i:ℕ) (hn:L.Nodup)
      (hb:(mergeTwice L f).2.testBit i=true) :
      ∃ k∈L, ∃ l∈L,k ≠ l ∧ (f k).testBit i=true ∧ (f l).testBit i=true := by
    induction L with
    | nil => simp [mergeTwice] at hb
    | cons k L ih =>
      have hn' := List.nodup_cons.mp hn
      change ((mergeTwice L f).2 ||| (f k &&& (mergeTwice L f).1)).testBit i=true at hb
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at hb
      rcases hb with h|⟨hk,h⟩
      · obtain ⟨a,ha,b,hb,hn,h1,h2⟩ := ih hn'.2 h
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hn,h1,h2⟩
      · obtain ⟨l,hl,hlb⟩ := (merge_one L f i).mp h
        exact ⟨k,List.mem_cons.mpr (Or.inl rfl), l,List.mem_cons_of_mem _ hl,
          fun h => hn'.1 (h.symm ▸ hl),hk,hlb⟩

  let idxChoices (K:ℕ) : List ℕ := (List.range K).map Nat.succ
  have mem_choices (K k:ℕ) : k∈idxChoices K ↔ 0 < k ∧ k ≤ K := by
    simp [idxChoices,List.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩; omega
    · intro h
      exact ⟨k-1,by omega,by omega⟩
  have idxChoices_nodup (K:ℕ) : (idxChoices K).Nodup :=
    List.Nodup.map (fun _ _ h=>Nat.succ.inj h) List.nodup_range

  let minusTwice (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P false)).2
  let plusOnce (M K:ℕ):ℕ :=
    let P:=primeMask (3*M) 1
    let L:=primeList M
    (mergeTwice (idxChoices K) (maskFor L P true)).1
  let wanted (lo hi:ℕ):ℕ := ((1 <<< (hi+1-lo))-1) <<< lo
  have wanted_bit (lo hi n:ℕ) (hl:lo ≤ n) (hh:n ≤ hi) :
      (wanted lo hi).testBit n=true := by
    dsimp [wanted]
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact ⟨hl,decide_eq_true (by omega)⟩

  have minus_certify (B M K:ℕ) (hM:3*M < 2^22) (h2:2 ≤ M) (hK:K ≤ (primeList M).length)
      (hb:fastDiff (wanted 44 B) (minusTwice M K)=0) (n:ℕ) (hn:44 ≤ n) (hnB:n ≤ B) :
      ∃ k l:ℕ, k ≠ l ∧ (0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime) ∧
        (0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime) := by
    have hw:=wanted_bit 44 B n hn hnB
    have hh:=congrArg (fun x=>x.testBit n) hb
    simp only [fastDiff_bit,hw,Bool.true_and,Nat.zero_testBit] at hh
    have hbit : (minusTwice M K).testBit n=true := by cases h:(minusTwice M K).testBit n <;> simp_all
    obtain ⟨k,hk,l,hl,hne,hb1,hb2⟩ := merge_two _ _ n (idxChoices_nodup K) hbit
    have hk' := (mem_choices K k).mp hk
    have hl' := (mem_choices K l).mp hl
    exact ⟨k,l,hne,maskFor_sound M n k hM h2 hk'.1 (hk'.2.trans hK) false hb1,
      maskFor_sound M n l hM h2 hl'.1 (hl'.2.trans hK) false hb2⟩

  have plus_certify (B M K:ℕ) (hM:3*M < 2^22) (h2:2 ≤ M) (hK:K ≤ (primeList M).length)
      (hb:fastDiff (wanted 5 B) (plusOnce M K)=0) (n:ℕ) (hn:5 ≤ n) (hnB:n ≤ B) :
      ∃ k:ℕ,0 < k ∧ 2*k < n ∧ (2*prime (n-k)+prime k).Prime := by
    have hw:=wanted_bit 5 B n hn hnB
    have hh:=congrArg (fun x=>x.testBit n) hb
    simp only [fastDiff_bit,hw,Bool.true_and,Nat.zero_testBit] at hh
    have hbit : (plusOnce M K).testBit n=true := by cases h:(plusOnce M K).testBit n <;> simp_all
    obtain ⟨k,hk,h⟩ := (merge_one _ _ n).mp hbit
    have hk' := (mem_choices K k).mp hk
    exact ⟨k,maskFor_sound M n k hM h2 hk'.1 (hk'.2.trans hK) true h⟩


  let smallA (n:ℕ):ℕ :=
    let L:=primeList 200
    let P:=primeMask 600 1
    ((Finset.Ioo 0 n).filter fun k =>
      2*k < n ∧ P.testBit (2*L.getD (n-k-1) 0 - L.getD (k-1) 0)=true).card

  have smallA_eq (n:ℕ) (hn:n ≤ 43) (hlen:43 ≤ (primeList 200).length) : a n=smallA n := by
    classical
    unfold a
    dsimp [smallA]
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hk,hkn⟩,h2,hpr⟩
      have h1 : 0 < n-k := by omega
      have hnk : n-k ≤ (primeList 200).length := by omega
      have hkL : k ≤ (primeList 200).length := by omega
      have hpm := prime_eq_list 200 (n-k) (by decide) (by decide) h1 hnk
      have hpk := prime_eq_list 200 k (by decide) (by decide) hk hkL
      have hmax : prime (n-k) ≤ 200 := by
        rw [hpm]
        exact ((primeList_mem 200 _ (by decide) (by decide)).mp
          (by rw [List.getD_eq_getElem _ _ (by omega : n-k-1 < (primeList 200).length)]
              exact List.getElem_mem _)).2
      refine ⟨⟨hk,hkn⟩,h2,?_⟩
      rw [←hpm,←hpk]
      have hbit := (prime_mask_bit 600 1 (2*prime (n-k)-prime k) (by decide) (by decide) (by decide)).mpr
        ⟨hpr,by omega⟩
      simpa using hbit
    · rintro ⟨⟨hk,hkn⟩,h2,hbit⟩
      have h1 : 0 < n-k := by omega
      have hnk : n-k ≤ (primeList 200).length := by omega
      have hkL : k ≤ (primeList 200).length := by omega
      rw [←prime_eq_list 200 (n-k) (by decide) (by decide) h1 hnk,
        ←prime_eq_list 200 k (by decide) (by decide) hk hkL] at hbit
      have hpr := (prime_mask_bit 600 1 (2*prime (n-k)-prime k) (by decide) (by decide) (by decide))
      simp only [one_mul] at hpr
      exact ⟨⟨hk,hkn⟩,h2,(hpr.mp hbit).1⟩

  let singletonList : Finset ℕ := {5,6,7,9,11,14,17,21,34,43}

  have small_checked (hL:43 ≤ (primeList 200).length)
      (hc:∀ n:Fin 44, (4 < n.val→0 < smallA n.val) ∧ (1 ≤ n.val→(smallA n.val=1 ↔ n.val∈singletonList))) :
      ∀ n:ℕ,n ≤ 43 → (4 < n→0 < a n) ∧ (1 ≤ n→(a n=1 ↔ n∈singletonList)) := by
    intro n hn
    rw [smallA_eq n hn hL]
    exact hc ⟨n,by omega⟩

  have two_witness_card (n k l:ℕ) (hne:k ≠ l)
      (hk:0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime)
      (hl:0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime) : 1 < a n := by
    classical
    unfold a
    apply Finset.one_lt_card_iff_nontrivial.mpr
    refine ⟨k,?_,l,?_,hne⟩
    · exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk.1,by omega⟩,hk.2⟩
    · exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl.1,by omega⟩,hl.2⟩


  have hmC : 64 ≤ (primeList 8000).length ∧ fastDiff (wanted 44 1000) (minusTwice 8000 64)=0 := checkedMinus
  have hpC : fastDiff (wanted 5 1000) (plusOnce 8000 64)=0 := checkedPlus
  have hsC : 43 ≤ (primeList 200).length ∧ (∀ n:Fin 44, (4 < n.val→0 < smallA n.val) ∧
      (1 ≤ n.val→(smallA n.val=1 ↔ n.val∈singletonList))) := checkedSmall
  have short := small_checked hsC.1 hsC.2
  have long : ∀ n : ℕ, 43 < n → 1 < a n := by
    intro n hn
    have two : ∃ k l : ℕ, k ≠ l ∧
        (0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime) ∧
        (0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime) := by
      by_cases hb : n ≤ 1000
      · exact minus_certify 1000 8000 64 (by decide) (by decide) hmC.1 hmC.2 n (by omega) hb
      by_cases hsmall : ∃ k l : ℕ, k ≠ l ∧ k ≤ 64 ∧ l ≤ 64 ∧
          (0 < k ∧ 2*k < n ∧ (2*prime (n-k)-prime k).Prime) ∧
          (0 < l ∧ 2*l < n ∧ (2*prime (n-l)-prime l).Prime)
      · obtain ⟨k,l,hkl,_,_,hk,hl⟩ := hsmall
        exact ⟨k,l,hkl,hk,hl⟩
      apply h1 n (by omega)
      intro k l hk hl hkg hlg
      by_contra hne
      exact hsmall ⟨k,l,hne,hk,hl,hkg,hlg⟩
    obtain ⟨k,l,hkl,hk,hl⟩ := two
    exact two_witness_card n k l hkl hk hl
  refine ⟨?_,?_,?_⟩
  · intro n hn
    by_cases h:n ≤ 43
    · exact (short n h).1 hn
    · have := long n (by omega)
      omega
  · intro n hn
    by_cases h:n ≤ 43
    · exact (short n h).2 hn
    · have hlong := long n (by omega)
      have hnot : n∉singletonList := by
        simp [singletonList]
        omega
      change (a n=1 ↔ n∈singletonList)
      exact ⟨fun h => by omega, fun h => False.elim (hnot h)⟩
  · intro n hn
    by_cases hb:n ≤ 1000
    · exact plus_certify 1000 8000 64 (by decide) (by decide) hmC.1 hpC n (by omega) hb
    by_cases hs:∃ k:ℕ, 0 < k ∧ k ≤ 64 ∧ 2*k < n ∧ (2*prime (n-k)+prime k).Prime
    · obtain ⟨k,hk,_,hkn,hpr⟩ := hs
      exact ⟨k,hk,hkn,hpr⟩
    apply h2 n (by omega)
    intro k hk hK hkn hpr
    exact hs ⟨k,hk,hK,hkn,hpr⟩

end OMA.R_oeis_a232502_R1
