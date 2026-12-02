import OMAReductions.R_mo_262802_R1

/-!
The common exponent provides an ordinary Fermat obstruction, independently
of the primitive equation. The two residual signatures have coprime
exponents or common exponent two. The latter forces an odd hypotenuse.
-/
namespace OMA.R_mo_262802_R1_H1_R1

private theorem not_one {z b c : ℕ} (hz : 1 < z) (hb : 2 ≤ b) (hc : b < c)
    (hd : z ∣ 1^c+1) : 1^(b+c)+(1+z)^b ≠ z^c := by
  norm_num at hd
  have hzle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hz2 : z=2 := by omega
  subst z
  intro eqn
  have h3 : ∀ t : ℕ, 3^t % 8 = 1 ∨ 3^t % 8 = 3 := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  have h2 : 8 ∣ 2^c := by
    change 2^3 ∣ 2^c
    exact pow_dvd_pow _ (by omega)
  have hm := congrArg (fun a : ℕ => a%8) eqn
  norm_num [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2] at hm
  rcases h3 b with hh | hh <;> rw [hh] at hm <;> norm_num at hm

private theorem sq_mod_four (n : ℕ) (h : n%2=1) : (n : ZMod 4)^2=1 := by
  have hr : n%4=1 ∨ n%4=3 := by omega
  rw [← ZMod.natCast_mod n 4]
  rcases hr with hh | hh <;> rw [hh] <;> decide

private theorem even_sq_mod_four (n : ℕ) (h : n%2=0) : (n : ZMod 4)^2=0 := by
  have hr : n%4=0 ∨ n%4=2 := by omega
  rw [← ZMod.natCast_mod n 4]
  rcases hr with hh | hh <;> rw [hh] <;> decide

private theorem hypotenuse_odd {x z b c : ℕ} (cop : x.Coprime z)
    (hb : 2 ∣ b) (hc : 2 ∣ c) (hcx : 0 < c)
    (eqn : x^(b+c)+(x+z)^b=z^c) : Odd z := by
  rw [Nat.odd_iff]
  by_contra! hn
  have hz : z%2=0 := by omega
  have hx : x%2=1 := by
    by_contra! hn
    have hx0 : 2 ∣ x := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h := Nat.dvd_gcd hx0 (Nat.dvd_iff_mod_eq_zero.mpr hz)
    rw [cop.gcd_eq_one] at h
    norm_num at h
  have hsum : (x+z)%2=1 := by omega
  obtain ⟨B,rfl⟩ := hb
  obtain ⟨C,rfl⟩ := hc
  have hC : C ≠ 0 := by omega
  have hh := congrArg (fun a : ℕ => (a : ZMod 4)) eqn
  push_cast at hh
  rw [← Nat.mul_add, pow_mul, pow_mul, pow_mul,
    sq_mod_four x hx, show ((x : ZMod 4)+z)^2=1 by
      exact_mod_cast sq_mod_four (x+z) hsum, even_sq_mod_four z hz] at hh
  simp [hC] at hh
  revert hh
  decide

/-- Ordinary Fermat obstruction for a shared exponent at least three. -/
def H1 : Prop := ∀ d : ℕ, 3 ≤ d → ¬3∣d → ¬4∣d → FermatLastTheoremFor d

/-- Primitive coprime exponents, excluding x=1. -/
def H2 : Prop := ∀ x z b c : ℕ, 1<x → x<z → 2≤b → b<c → x.Coprime z →
    Nat.gcd b c=1 → (b=2 → 5≤c ∧ Odd c) →
    z∣x^c+1 → x∣z^(c-b)-1 → (x:ZMod (x+z))^b=(-1:ZMod (x+z))^c →
    (c=b+1 → ∃ k : ℕ, z=1+k*x ∧ k≡b [MOD x]) →
    x^(b+c)+(x+z)^b≠z^c

/-- Primitive Pythagorean powers; here both exponents are even and z is odd. -/
def H3 : Prop := ∀ x z b c : ℕ, 1<x → x<z → 4≤b → b<c → x.Coprime z →
    Nat.gcd b c=2 → Odd z →
    z∣x^c+1 → x∣z^(c-b)-1 → (x:ZMod (x+z))^b=(-1:ZMod (x+z))^c →
    x^(b+c)+(x+z)^b≠z^c

theorem main : H1 → H2 → H3 → OMA.R_mo_262802_R1.H1 := by
  intro flt one two x z b c hx hlt hb hc cop h3 h4 b2 zd xd zm consec eqn
  have hx1 : 1 < x := by
    by_contra! h
    obtain rfl : x=1 := by omega
    exact not_one hlt hb hc zd eqn
  let d := Nat.gcd b c
  have hd : 0 < d := Nat.gcd_pos_of_pos_left c (by omega : 0 < b)
  by_cases d1 : d=1
  · exact one x z b c hx1 hlt hb hc cop d1 b2 zd xd zm consec eqn
  by_cases d2 : d=2
  · have hbEven : 2 ∣ b := d2 ▸ Nat.gcd_dvd_left b c
    have hcEven : 2 ∣ c := d2 ▸ Nat.gcd_dvd_right b c
    have hb4 : 4 ≤ b := by
      by_contra! h
      have e : b=2 := by omega
      have odd := Nat.odd_iff.mp (b2 e).2
      omega
    exact two x z b c hx1 hlt hb4 hc cop d2
      (hypotenuse_odd cop hbEven hcEven (by omega) eqn) zd xd zm eqn
  have hd3 : 3 ≤ d := by omega
  exact OMA.R_mo_262802_R1.fermat_obstruction hx (by omega) eqn d
    (flt d hd3 h3 h4) (dvd_refl d)

end OMA.R_mo_262802_R1_H1_R1
