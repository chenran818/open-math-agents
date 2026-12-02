import OMAReductions.R_oeis_a033235_R1

-- Reduction oeis-a033235.R1.H2.R1 of step oeis-a033235.R1.H2
-- Credit: @chenran818

namespace OMA.R_oeis_a033235_R1_H2_R1
open Polynomial

-- The following recurrence lemma is reused from parent R1 by @hafidh561.
/-- `b n` is the value of the fixed linear functional `2 a0 + a1 - a3` on the
remainder of `X^n` modulo `X^4 + X^3 + X^2 - X + 1`. -/
private theorem key (n : ℕ) :
    ∃ a0 a1 a2 a3 : ℤ,
      (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial ℤ) ∣
        (X ^ n - (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3)) ∧
      OMA.S_oeis_a033235.b n = 2 * a0 + a1 - a3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n
      · exact ⟨1, 0, 0, 0, by simp, by rfl⟩
      · exact ⟨0, 1, 0, 0, by simp, by rfl⟩
      · exact ⟨0, 0, 1, 0, by simp, by rfl⟩
      · exact ⟨0, 0, 0, 1, by simp, by rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨b0, b1, b2, b3, hbdiv, hbb⟩ := ih m (by omega)
      obtain ⟨c0, c1, c2, c3, hcdiv, hcb⟩ := ih (m + 1) (by omega)
      obtain ⟨d0, d1, d2, d3, hddiv, hdb⟩ := ih (m + 2) (by omega)
      obtain ⟨e0, e1, e2, e3, hediv, heb⟩ := ih (m + 3) (by omega)
      refine ⟨-e0 - d0 + c0 - b0, -e1 - d1 + c1 - b1, -e2 - d2 + c2 - b2,
        -e3 - d3 + c3 - b3, ?_, ?_⟩
      · have hEq : (X ^ (m + 4) - (C (-e0 - d0 + c0 - b0) + C (-e1 - d1 + c1 - b1) * X
              + C (-e2 - d2 + c2 - b2) * X ^ 2 + C (-e3 - d3 + c3 - b3) * X ^ 3) : Polynomial ℤ)
            = -(X ^ (m + 3) - (C e0 + C e1 * X + C e2 * X ^ 2 + C e3 * X ^ 3))
              - (X ^ (m + 2) - (C d0 + C d1 * X + C d2 * X ^ 2 + C d3 * X ^ 3))
              + (X ^ (m + 1) - (C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3))
              - (X ^ m - (C b0 + C b1 * X + C b2 * X ^ 2 + C b3 * X ^ 3))
              + X ^ m * (X ^ 4 + X ^ 3 + X ^ 2 - X + 1) := by
          simp only [map_add, map_sub, map_neg]
          ring
        rw [hEq]
        exact dvd_add (dvd_sub (dvd_add (dvd_sub (dvd_neg.mpr hediv) hddiv) hcdiv) hbdiv)
          (dvd_mul_left _ _)
      · rw [show OMA.S_oeis_a033235.b (m + 4)
            = - OMA.S_oeis_a033235.b (m + 3) - OMA.S_oeis_a033235.b (m + 2)
              + OMA.S_oeis_a033235.b (m + 1) - OMA.S_oeis_a033235.b m from rfl]
        rw [heb, hdb, hcb, hbb]
        ring


/-- A finite-field Frobenius test. The linear functional (2a_0+a_1-a_3)
on the unique degree-at-most-three remainder of X^p detects X^p=X. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ a0 a1 a2 a3 : ZMod p,
    (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣
      (X ^ p - (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3)) →
    2 * a0 + a1 - a3 = 1 →
    (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣ (X ^ p - X)

/-- Independent arithmetic step: splitting of the quartic implies representation
by the principal form of discriminant -220. -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
    (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣ (X ^ p - X) →
    ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 55 * y ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a033235_R1.H2 := by
  intro h1 h2 p hp hpdiv
  obtain ⟨a0,a1,a2,a3,hdiv,hb⟩ := key p
  haveI : Fact p.Prime := ⟨hp⟩
  have hmap : (X ^ 4 + X ^ 3 + X ^ 2 - X + 1 : Polynomial (ZMod p)) ∣
      (X ^ p - (C (a0 : ZMod p) + C (a1 : ZMod p) * X + C (a2 : ZMod p) * X ^ 2
        + C (a3 : ZMod p) * X ^ 3)) := by
    have h := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hdiv
    simpa [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one] using h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (OMA.S_oeis_a033235.b p - 1) p).mpr hpdiv
  rw [hb] at hz
  push_cast at hz
  exact h2 p hp (h1 p hp _ _ _ _ hmap (sub_eq_zero.mp hz))

end OMA.R_oeis_a033235_R1_H2_R1
