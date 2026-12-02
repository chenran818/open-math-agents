import OMAReductions.R_OeisA191004_conjecture_3_R1

/-! When 3 divides the odd successor m+1, the local character at 3 is automatic:
both Goldbach primes exceeding 3 have residue 1 mod 3. Strip this factor from the
local tests, including every power of 3 (using the already checked CRT equivalence). -/
-- Credit: @chenran818

namespace OMA.R_OeisA191004_conjecture_3_R1_H2_R1

open OMA.R_OeisA191004_conjecture_3_R1

private theorem auto_three {m p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : m = p+q) (hle : q ≤ m/2) (hgt : 3 < q) (h3 : 3 ∣ m+1) :
    jacobiSym (((q+1)/2) : ℤ) 3 = 1 := by
  have hpg : 3 < p := by omega
  have hpm : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hqm : q % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hm := Nat.mod_eq_zero_of_dvd h3
  have h1 : q % 3 = 1 := by omega
  have hqo : q % 2 = 1 := by rcases hq.eq_two_or_odd with h | h <;> omega
  calc
    jacobiSym (((q+1)/2) : ℤ) 3 = jacobiSym 1 3 := by
      apply jacobiSym.mod_left'
      omega
    _ = 1 := jacobiSym.one_left 3

/-- When 3 divides m+1 only the other distinct prime divisors need a character test.
In particular for 3^a*r^b with r prime distinct from 3 this is one local test. -/
def H1 : Prop := ∀ m : ℕ, 100000 < m → Even m →
    (¬∃ r k : ℕ, r.Prime ∧ m+1=r^(k+1)) → ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    3 ∣ m+1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q ∧ q ≤ m / 2 ∧ 3 < q ∧
      ∀ r ∈ (m+1).primeFactors, r ≠ 3 → jacobiSym (((q+1)/2) : ℤ) r = 1

/-- The residual moduli with no factor 3. -/
def H2 : Prop := ∀ m : ℕ, 100000 < m → Even m →
    (¬∃ r k : ℕ, r.Prime ∧ m+1=r^(k+1)) → ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ¬3 ∣ m+1 →
    ∃ z : (ZMod (m+1))ˣ,
      let p := (-(2*(z : ZMod (m+1))^2)).val
      p.Prime ∧ (m-p).Prime ∧ m ≤ 2*p

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_3_R1.H2 := by
  intro h1 h2 m hm he hpow hdiag hs hn
  by_cases h3 : 3 ∣ m+1
  · obtain ⟨p,q,hp,hq,hsum,hqle,hqgt,hloc⟩ := h1 m hm he hpow hdiag hs hn h3
    have hall : ∀ r ∈ (m+1).primeFactors, jacobiSym (((q+1)/2) : ℤ) r = 1 := by
      intro r hr
      by_cases h : r = 3
      · subst r
        exact auto_three hp hq hsum hqle hqgt h3
      · exact hloc r hr h
    obtain ⟨z,hunit,hz⟩ := (Sun191004CRT.goldbach_iff_square (show 8 < m by omega)
      he hp hq hsum hqle).mp hall
    obtain ⟨u,rfl⟩ := hunit
    refine ⟨u,?_⟩
    have hv : (-(2*(u : ZMod (m+1))^2)).val = p := by
      rw [hz,neg_neg,ZMod.val_natCast_of_lt (show p < m+1 by omega)]
    rw [hv]
    exact ⟨hp,by rwa [show m-p=q by omega],by omega⟩
  · exact h2 m hm he hpow hdiag hs hn h3

end OMA.R_OeisA191004_conjecture_3_R1_H2_R1
