import OMAReductions.R_OeisA191004_conjecture_3_R1

/-! Prime power successors: the base-three case has no character constraint once
both Goldbach primes exceed three. Separate this sparse family, shifted prime
successors, and proper powers of primes at least five. -/
-- Credit: @chenran818

namespace OMA.R_OeisA191004_conjecture_3_R1_H1_R1

private theorem three_square {m p : ℕ} (h3 : 3 ∣ m+1)
    (hp : p.Prime) (hq : (m-p).Prime) (hle : p ≤ m)
    (hord : m ≤ 2*p) (hqgt : 3 < m-p) :
    ∃ z : (ZMod 3)ˣ, 2*(z : ZMod 3)^2 = -(p : ZMod 3) := by
  have hpg : 3 < p := by omega
  have hpn : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hqn : (m-p) % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hm := Nat.mod_eq_zero_of_dvd h3
  have hpr : p % 3 = 1 := by omega
  have hcast : (p : ZMod 3) = 1 := by
    change (p : ZMod 3) = ((1 : ℕ) : ZMod 3)
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
      change p % 3 = 1 % 3
      omega)
  refine ⟨1,?_⟩
  rw [hcast]
  decide

/-- Ordinary Goldbach for successors that are powers of 3 (excluding prime 3
itself as the smaller summand). All character conditions are removed. -/
def H1 : Prop := ∀ m k : ℕ, 100000 < m → Even m → m+1=3^(k+1) →
    ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ∃ p : ℕ, p ≤ m ∧ m ≤ 2*p ∧ p.Prime ∧ (m-p).Prime ∧ 3 < m-p

/-- Shifted primes, with no exponent parameter or prime-power identification. -/
def H2 : Prop := ∀ m : ℕ, 100000 < m → Even m → (m+1).Prime →
    ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ∃ p : ℕ, p ≤ m ∧ m ≤ 2*p ∧ p.Prime ∧ (m-p).Prime ∧
      ∃ z : (ZMod (m+1))ˣ, 2*(z : ZMod (m+1))^2 = -(p : ZMod (m+1))

/-- Proper prime powers, with prime base at least 5. -/
def H3 : Prop := ∀ m r k : ℕ, 100000 < m → Even m → r.Prime → 5 ≤ r →
    1 ≤ k → m+1=r^(k+1) →
    ¬(m/2).Prime →
    (∀ q s : ℕ, q.Prime → q ≤ m/2 → q+1=2*s^2 → ¬(m-q).Prime) →
    ¬((m-3).Prime ∧ ∃ x y : ℤ, IsCoprime x y ∧ (m : ℤ)+1=x^2-2*y^2) →
    ∃ p : ℕ, p ≤ m ∧ m ≤ 2*p ∧ p.Prime ∧ (m-p).Prime ∧
      ∃ z : (ZMod r)ˣ, 2*(z : ZMod r)^2 = -(p : ZMod r)

theorem main : H1 → H2 → H3 → OMA.R_OeisA191004_conjecture_3_R1.H1 := by
  intro h1 h2 h3 m r k hm he hr hpow hdiag hs hn
  by_cases hr3 : r = 3
  · subst r
    obtain ⟨p,hpm,hmp,hp,hq,hqgt⟩ := h1 m k hm he hpow hdiag hs hn
    have hd : 3 ∣ m+1 := by rw [hpow]; exact dvd_pow_self _ (by omega)
    exact ⟨p,hpm,hmp,hp,hq,three_square hd hp hq hpm hmp hqgt⟩
  have hrg : 5 ≤ r := by
    have hr2 : r ≠ 2 := by
      intro h
      subst r
      have hd : 2 ∣ m+1 := by rw [hpow]; exact dvd_pow_self _ (by omega)
      rcases he with ⟨j,hj⟩
      rcases hd with ⟨a,ha⟩
      omega
    have hr4 : r ≠ 4 := by intro h; subst r; exact (by decide : ¬ Nat.Prime 4) hr
    have := hr.two_le
    omega
  cases k with
  | zero =>
    have heq : m+1=r := by simpa using hpow
    subst r
    exact h2 m hm he hr hdiag hs hn
  | succ k =>
    exact h3 m r (k+1) hm he hr hrg (by omega) hpow hdiag hs hn

end OMA.R_OeisA191004_conjecture_3_R1_H1_R1
