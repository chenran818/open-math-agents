import OMAReductions.R_oeis_a110074_R1

-- Reduction oeis-a110074.R1.H1.R1 of step oeis-a110074.R1.H1
-- Credit: @chenran818

namespace OMA.R_oeis_a110074_R1_H1_R1

open Finset

private theorem lehmer_not_both {v p : ℕ} (hp : p.Prime) (hd : p∣v)
    (he : 2*v.totient+1=v) : ¬p∣v.totient := by
  intro h
  have h1 : p∣2*v.totient := h.trans (dvd_mul_left _ _)
  have h2 : p∣2*v.totient+1 := by rw [he]; exact hd
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h2 h1)

private theorem lehmer_squarefree {v : ℕ} (he : 2*v.totient+1=v) : Squarefree v := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hd' : p^2∣v := by simpa [pow_two] using hd
  have ht := Nat.totient_dvd_of_dvd hd'
  rw [Nat.totient_prime_pow hp (by decide : 0<2), show 2-1=1 by decide,pow_one] at ht
  exact lehmer_not_both hp ((dvd_mul_right p p).trans hd) he ((dvd_mul_right _ _).trans ht)

private theorem not_seven_totient {v : ℕ} (hv : 1<v)
    (he : 2*v.totient+1=v) (hq : (6*v+1).Prime) : ¬7∣v.totient := by
  rintro ⟨a,ha⟩
  have h : 7∣6*v+1 := ⟨12*a+1,by omega⟩
  have hq' := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq).mp h
  omega

private theorem primes_ge_five {v p : ℕ} (hc : Nat.Coprime 6 v)
    (hp : p ∈ v.primeFactors) : 5≤p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h2 : ¬2∣v := (Nat.prime_two.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_left (by decide : 2∣6)))
  have h3 : ¬3∣v := (Nat.prime_three.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_left (by decide : 3∣6)))
  have := hpr.two_le
  by_contra! h
  interval_cases p <;> contradiction

private theorem prod_pred_mod3 {S : Finset ℕ}
    (hS : ∀ p∈S,p.Prime ∧ 5≤p) :
    (∏ p ∈ S,(p-1))%3 ≠ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hnot ih =>
    rw [Finset.prod_insert (f := fun p : ℕ => p-1) hnot, Nat.mul_mod]
    have hp := hS p (mem_insert_self _ _)
    have hpd : ¬3∣p := fun hd =>
      (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp hd)
    have hp2 : (p-1)%3 = 0 ∨ (p-1)%3 = 1 := by
      have h : p%3≠0 := fun h=>hpd (Nat.dvd_of_mod_eq_zero h)
      omega
    have hS' := ih (fun q hq => hS q (mem_insert_of_mem hq))
    rcases hp2 with h|h <;> simp [h,hS']

private theorem lehmer_defect {v : ℕ} (hv : 1<v) (hc : Nat.Coprime 6 v)
    (he : 2*v.totient+1=v) (hq : (6*v+1).Prime) :
    ∃ (S : Finset ℕ) (r : ℕ), S.Nonempty ∧ r.Prime ∧ 5≤r ∧
      (∀ p∈S,p.Prime ∧ 5≤p ∧ p<r) ∧
      (∀ p∈insert r S,¬7∣p-1) ∧
      (∀ p∈insert r S,∀ q∈insert r S,¬p∣q-1) ∧
      let A := ∏ p∈S,p
      let B := ∏ p∈S,(p-1)
      let D := 2*B-A
      5≤D ∧ ¬3∣D ∧ D∣A-1 ∧
      r = (2*B-1)/D ∧ (6*A*r+1).Prime := by
  classical
  have hn : v.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hh
    have := Nat.primeFactors_eq_empty.mp hh
    omega
  let r := v.primeFactors.max' hn
  have hrm : r∈v.primeFactors := Finset.max'_mem _ hn
  have hrp := Nat.prime_of_mem_primeFactors hrm
  have hr5 := primes_ge_five hc hrm
  let S := v.primeFactors.erase r
  have heqS : insert r S = v.primeFactors := Finset.insert_erase hrm
  have hS : ∀ p∈S,p.Prime∧5≤p∧p<r := by
    intro p hp
    have hpv := Finset.mem_of_mem_erase hp
    exact ⟨Nat.prime_of_mem_primeFactors hpv,primes_ge_five hc hpv,
      lt_of_le_of_ne (Finset.le_max' _ _ hpv) (Finset.ne_of_mem_erase hp)⟩
  let A := ∏ p∈S,p
  let B := ∏ p∈S,(p-1)
  let D := 2*B-A
  have hA : 0<A := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hB : 0<B := Finset.prod_pos (f := fun p : ℕ => p-1) (fun p hp => by have := (hS p hp).2.1; omega)
  have hAv : r*A=v := by
    dsimp [A,S]
    rw [Finset.mul_prod_erase _ (fun p=>p) hrm, Nat.prod_primeFactors_of_squarefree (lehmer_squarefree he)]
  have hBv : (r-1)*B=v.totient := by
    have h := Nat.totient_mul_prod_primeFactors v
    rw [Nat.prod_primeFactors_of_squarefree (lehmer_squarefree he)] at h
    have h' : v.totient=∏ p∈v.primeFactors,(p-1) := (Nat.mul_right_cancel (by omega : 0<v) (by simpa [mul_comm] using h))
    rw [h',← Finset.mul_prod_erase _ (fun p=>p-1) hrm]
  have hSnon : S.Nonempty := by
    by_contra! h
    have hh : S=∅ := h
    have hv' : v=r := by simpa [A,hh] using hAv.symm
    rw [hv',Nat.totient_prime hrp] at he
    omega
  have h7 : ∀ p∈insert r S,¬7∣p-1 := by
    intro p hp hd
    rw [heqS] at hp
    have ht := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at ht
    exact not_seven_totient hv he hq (hd.trans ht)
  have hpair : ∀ p∈insert r S,∀ q∈insert r S,¬p∣q-1 := by
    intro p hp q hq hd
    rw [heqS] at hp hq
    have ht := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hq)] at ht
    exact lehmer_not_both (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) he (hd.trans ht)
  have hbal : r*A = 2*((r-1)*B)+1 := by rw [hAv,hBv,he]
  have hrec : 2*B*r = r*A+(2*B-1) := by
    nlinarith only [hbal,show r-1+1=r by omega,show 2*B-1+1=2*B by omega]
  have hAB : A<2*B := by
    by_contra! h
    have hh := Nat.mul_le_mul_right r h
    rw [mul_comm A r] at hh
    omega
  have hD : 0<D := by dsimp [D]; omega
  have hDr : D*r=2*B-1 := by
    dsimp [D]
    rw [Nat.sub_mul]
    rw [hrec,mul_comm A r]
    omega
  have hdvd : D∣A-1 := by
    have hd : D∣2*B-1 := ⟨r,hDr.symm⟩
    have hd' : 2*B-1=D+(A-1) := by dsimp [D]; omega
    rw [hd'] at hd
    have hh := Nat.dvd_sub hd (dvd_refl D)
    simpa using hh
  have hD1 : D≠1 := by
    intro h1
    have har : A=r := by rw [h1,one_mul] at hDr; dsimp [D] at h1; omega
    obtain ⟨p,hp⟩ := hSnon
    have hd : p∣A := Finset.dvd_prod_of_mem (fun p=>p) hp
    rw [har] at hd
    exact (ne_of_lt (hS p hp).2.2) ((Nat.prime_dvd_prime_iff_eq (hS p hp).1 hrp).mp hd)
  have hAodd : Odd A := by
    have hvodd : Odd v := Nat.odd_iff.mpr (by omega)
    rw [← hAv] at hvodd
    exact Nat.Odd.of_mul_right hvodd
  have hDodd : D%2=1 := by have := Nat.odd_iff.mp hAodd; dsimp [D]; omega
  have hD3 : ¬3∣D := by
    intro h
    have hh := prod_pred_mod3 (S:=S) (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
    change B%3≠2 at hh
    have hd := h.trans hdvd
    have hsum : D+A=2*B := by dsimp [D]; omega
    omega
  refine ⟨S,r,hSnon,hrp,hr5,hS,h7,hpair,?_,hD3,hdvd,?_,?_⟩
  · have hDmod : D%3≠0 := fun hh => hD3 (Nat.dvd_of_mod_eq_zero hh)
    change 5≤D
    omega
  · rw [← hDr, Nat.mul_div_cancel_left _ hD]
  · rw [mul_assoc,mul_comm A r,hAv]
    exact hq

-- Exact bound for the next member in a sorted prime-factor search.
theorem prefix_tail_bound (A B L : ℕ) (T : Finset ℕ) (hL : 1<L)
    (hT : ∀ p∈T,L≤p)
    (h : 2*B*(∏ p∈T,(p-1)) < A*(∏ p∈T,p)) :
    2*B*(L-1)^T.card < A*L^T.card := by
  let P := ∏ p∈T,p
  let Q := ∏ p∈T,(p-1)
  have hprod : (L-1)^T.card*P ≤ L^T.card*Q := by
    change (L-1)^T.card*(∏ p∈T,p) ≤ L^T.card*(∏ p∈T,(p-1))
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have hlp := hT p hp
    have heq : (L-1)*p = L*p-p := by rw [Nat.sub_mul,one_mul]
    have heq' : L*(p-1) = L*p-L := by rw [Nat.mul_sub,mul_one]
    rw [heq,heq']
    omega
  have hpow : 0<(L-1)^T.card := pow_pos (by omega) _
  have hh : (2*B*(L-1)^T.card)*Q < (A*L^T.card)*Q := calc
    _ = 2*B*Q*(L-1)^T.card := by ring
    _ < (A*P)*(L-1)^T.card := Nat.mul_lt_mul_of_pos_right h hpow
    _ = A*((L-1)^T.card*P) := by ring
    _ ≤ A*(L^T.card*Q) := Nat.mul_le_mul_left _ hprod
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right hh


/-- Finite-rank defect search: at most thirteen prime factors including
the completion prime r. A deterministic exact-integer branch search
using prefix_tail_bound finds no completion divisor in this range.
This is a hypothesis pending kernel verification of that search. -/
def H1 : Prop := ∀ (S : Finset ℕ) (r : ℕ), S.Nonempty → S.card ≤ 12 →
  r.Prime → 5≤r → (∀ p∈S,p.Prime ∧ 5≤p ∧ p<r) →
  (∀ p∈insert r S,¬7∣p-1) →
  (∀ p∈insert r S,∀ q∈insert r S,¬p∣q-1) →
  let A := ∏ p∈S,p
  let B := ∏ p∈S,(p-1)
  let D := 2*B-A
  5≤D → ¬3∣D → D∣A-1 → r=(2*B-1)/D → False

/-- Remaining higher-rank prime sets. The largest prime is no longer
independent: it is determined by a positive defect dividing A-1.
The prime test at 6Ar+1, the exclusion of 7 from every p-1, and the
pairwise nondivisibility restrictions are retained. -/
def H2 : Prop := ∀ (S : Finset ℕ) (r : ℕ), S.Nonempty → 12 < S.card →
  r.Prime → 5≤r → (∀ p∈S,p.Prime ∧ 5≤p ∧ p<r) →
  (∀ p∈insert r S,¬7∣p-1) →
  (∀ p∈insert r S,∀ q∈insert r S,¬p∣q-1) →
  let A := ∏ p∈S,p
  let B := ∏ p∈S,(p-1)
  let D := 2*B-A
  5≤D → ¬3∣D → D∣A-1 → r=(2*B-1)/D → (6*A*r+1).Prime → False

theorem main : H1 → H2 → OMA.R_oeis_a110074_R1.H1 := by
  intro h1 h2 v hv hc he hq
  obtain ⟨S,r,hS,hr,hr5,hsmall,h7,hpair,hD,hD3,hdvd,hrec,hprime⟩ :=
    lehmer_defect hv hc he hq
  by_cases hcard : S.card ≤ 12
  · exact h1 S r hS hcard hr hr5 hsmall h7 hpair hD hD3 hdvd hrec
  · exact h2 S r hS (lt_of_not_ge hcard) hr hr5 hsmall h7 hpair hD hD3 hdvd hrec hprime

end OMA.R_oeis_a110074_R1_H1_R1
