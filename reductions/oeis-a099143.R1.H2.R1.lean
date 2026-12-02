import OMAReductions.R_oeis_a099143_R1

-- Credit: @chenran818
-- uses note #562185
-- uses note #562199
-- uses note #700223
namespace OMA.R_oeis_a099143_R1_H2_R1
open OMA.S_oeis_a099143 OMA.R_oeis_a099143_R1

private theorem exists_critical {n : ℕ} (hn : 1 < n) :
    ∃ p, p.Prime ∧ p ∣ n ∧
      (kempner n-1).factorial.factorization p < n.factorization p ∧
      n.factorization p ≤ (kempner n).factorial.factorization p ∧
      p ∣ kempner n ∧ kempner n ≤ p*n.factorization p := by
  let m := kempner n
  obtain ⟨hm,hd⟩ := kempner_spec (show 1 ≤ n by omega)
  change 1 ≤ m at hm
  change n ∣ m.factorial at hd
  have hmg : 1 < m := by
    by_contra! hh
    have he : m=1 := by omega
    rw [he,Nat.factorial_one] at hd
    exact (by omega : ¬ n ≤ 1) (Nat.le_of_dvd (by decide) hd)
  have hno : ¬ n ∣ (m-1).factorial := fun h =>
    (by omega : ¬ m ≤ m-1) (kempner_le (by omega) h)
  have hneq : n ≠ 0 := by omega
  obtain ⟨p,hp⟩ : ∃ p, (m-1).factorial.factorization p < n.factorization p := by
    by_contra! h
    exact hno ((Nat.factorization_le_iff_dvd hneq (Nat.factorial_ne_zero _)).mp h)
  have hpp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime n h] at hp
    omega
  have hcurrent := (Nat.factorization_le_iff_dvd hneq (Nat.factorial_ne_zero _)).mpr hd p
  have hmdiv : p ∣ m := by
    by_contra hnd
    have hf : m.factorial = m*(m-1).factorial := by
      have hh := Nat.factorial_succ (m-1)
      rwa [Nat.sub_add_cancel hm] at hh
    rw [hf,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,zero_add] at hcurrent
    omega
  have hbound : m ≤ p*n.factorization p := by
    by_contra! hh
    have hdvd : p^(n.factorization p) ∣ (p*n.factorization p).factorial := by
      rw [hpp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),Nat.factorization_factorial_mul hpp]
      omega
    have old : p^(n.factorization p) ∣ (m-1).factorial :=
      hdvd.trans (Nat.factorial_dvd_factorial (by omega))
    exact hp.not_ge ((hpp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp old)
  exact ⟨p,hpp,Nat.dvd_of_factorization_pos (by omega),hp,hcurrent,hmdiv,hbound⟩

private theorem product_dvd {k m : ℕ} (hodd : Odd k) (hk : k ∣ m) (hs : k+6 ∣ m) :
    k*(k+6) ∣ 3*m := by
  let d := Nat.gcd k (k+6)
  have h6 : d ∣ 6 := by
    simpa [d] using Nat.dvd_sub (Nat.gcd_dvd_right k (k+6)) (Nat.gcd_dvd_left k (k+6))
  have h2 : ¬ 2 ∣ d := by
    intro hd
    have hk2 := hd.trans (Nat.gcd_dvd_left k (k+6))
    obtain ⟨a,ha⟩ := hodd
    omega
  have h3 : d ∣ 3 := by
    have hd := Nat.le_of_dvd (by decide : 0<6) h6
    interval_cases d <;> simp_all
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul h3 (Nat.lcm_dvd hk hs)

private theorem three_small {k : ℕ} (hk : 1 < k) :
    k.factorization 3 ≤ 1 ∨ (k+6).factorization 3 ≤ 1 := by
  by_contra! h
  have hA := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mpr
    (show 2 ≤ k.factorization 3 by omega)
  have hB := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : k+6 ≠ 0)).mpr
    (show 2 ≤ (k+6).factorization 3 by omega)
  have hh := Nat.dvd_sub hB hA
  have : (3:ℕ)^2 ∣ 6 := by simpa using hh
  exact (by decide : ¬ (3:ℕ)^2 ∣ 6) this

/-- Arithmetic residual when one of the distinct critical primes is three.
The other input then has 3-adic valuation exactly one. -/
def H1 : Prop :=
  ∀ k m p q : ℕ, 1 < k → Odd k → p.Prime → q.Prime → p ≠ q →
    3 ≤ p → 3 ≤ q → (p=3 ∨ q=3) →
    (k.factorization 3 = 1 ∨ (k+6).factorization 3 = 1) →
    p*q ∣ m → p^q ∣ k → q^p ∣ k+6 →
    k ∣ m.factorial → k+6 ∣ m.factorial →
    k*(k+6) ∣ 3*m.factorial →
    (m-1).factorial.factorization p < k.factorization p →
    (m-1).factorial.factorization q < (k+6).factorization q → False

/-- The remaining distinct critical primes are both at least five.
Their powers divide the two inputs and the common index is a multiple
of their product. -/
def H2 : Prop :=
  ∀ k m p q : ℕ, 1 < k → Odd k → p.Prime → q.Prime → p ≠ q →
    5 ≤ p → 5 ≤ q →
    p*q ∣ m → p^q ∣ k → q^p ∣ k+6 →
    k ∣ m.factorial → k+6 ∣ m.factorial →
    k*(k+6) ∣ 3*m.factorial →
    (m-1).factorial.factorization p < k.factorization p →
    (m-1).factorial.factorization q < (k+6).factorization q → False

theorem main : H1 → H2 → OMA.R_oeis_a099143_R1.H2 := by
  intro h1 h2 k hk hodd hnp hnp' he
  have hk' : 1 < k := by
    by_contra! h
    have hEq : k=1 := by omega
    subst k
    exact hnp' (by decide)
  let m := kempner k
  obtain ⟨p,hp,hpd,hpold,hpcur,hpm,hpbound⟩ := exists_critical hk'
  obtain ⟨q,hq,hqd,hqold,hqcur,hqm,hqbound⟩ := exists_critical (show 1 < k+6 by omega)
  rw [← he] at hqold hqcur hqm hqbound
  have hpm' : p ∣ m := hpm
  have hqm' : q ∣ m := hqm
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpd
    obtain ⟨a,ha⟩ := hodd
    omega
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqd
    obtain ⟨a,ha⟩ := hodd
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hkd : k ∣ m.factorial := (kempner_spec hk).2
  have hs : k+6 ∣ m.factorial := by
    dsimp [m]
    rw [he]
    exact (kempner_spec (show 1 ≤ k+6 by omega)).2
  have hpq : p ≠ q := by
    intro hpq
    subst q
    have hd : p ∣ 6 := by simpa using Nat.dvd_sub hqd hpd
    have hcases := hp.dvd_mul.mp (show p ∣ 2*3 from hd)
    have h3 : p = 3 := by
      rcases hcases with h2' | h3'
      · exact (hp2 ((Nat.dvd_prime Nat.prime_two).mp h2' |>.resolve_left hp.ne_one)).elim
      · exact (Nat.dvd_prime Nat.prime_three).mp h3' |>.resolve_left hp.ne_one
    subst p
    have hm : m ≤ 3 := by
      rcases three_small hk' with ha | hb
      · change m ≤ 3*k.factorization 3 at hpbound
        omega
      · change m ≤ 3*(k+6).factorization 3 at hqbound
        omega
    have hfact := Nat.factorial_le hm
    norm_num at hfact
    have hh := Nat.le_of_dvd (Nat.factorial_pos _) hs
    omega
  have hd := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpm' hqm'
  have hmpos : 0 < m := (kempner_spec hk).1
  have hle : p*q ≤ m := Nat.le_of_dvd hmpos hd
  have hc₁ : q ≤ k.factorization p :=
    Nat.le_of_mul_le_mul_left (hle.trans hpbound) hp.pos
  have hc₂ : p ≤ (k+6).factorization q :=
    Nat.le_of_mul_le_mul_left (by rw [mul_comm p q] at hle; exact hle.trans hqbound) hq.pos
  have hkp := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mpr hc₁
  have hks := (hq.pow_dvd_iff_le_factorization (by omega : k+6 ≠ 0)).mpr hc₂
  have hprod := product_dvd hodd hkd hs
  by_cases h3 : p=3 ∨ q=3
  · have hd3 : 3 ∣ k := by
      rcases h3 with he | he
      · simpa [he] using hpd
      · have hh : 3 ∣ k+6 := by simpa [he] using hqd
        simpa using Nat.dvd_sub hh (by decide : 3 ∣ 6)
    have hd3' : 3 ∣ k+6 := Nat.dvd_add hd3 (by decide)
    have hv3 : 1 ≤ k.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization
        (by omega : k ≠ 0)).mp (by simpa using hd3)
    have hv3' : 1 ≤ (k+6).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization
        (by omega : k+6 ≠ 0)).mp (by simpa using hd3')
    have hval : k.factorization 3=1 ∨ (k+6).factorization 3=1 := by
      rcases three_small hk' with h | h <;> omega
    exact h1 k m p q hk' hodd hp hq hpq hp3 hq3 h3 hval hd hkp hks hkd hs hprod hpold hqold
  · have hp5 : 5 ≤ p := by
      by_contra! h
      interval_cases p <;> (try norm_num at hp) <;> norm_num at h3
    have hq5 : 5 ≤ q := by
      by_contra! h
      interval_cases q <;> (try norm_num at hq) <;> norm_num at h3
    exact h2 k m p q hk' hodd hp hq hpq hp5 hq5 hd hkp hks hkd hs hprod hpold hqold

end OMA.R_oeis_a099143_R1_H2_R1
