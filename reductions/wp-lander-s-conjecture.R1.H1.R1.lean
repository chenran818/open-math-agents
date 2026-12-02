import OMAReductions.R_wp_lander_s_conjecture_R1

-- Credit: @chenran818
/-!
# Prime-power order obstructions before the mixed-order case
Leung, Ma and Schmidt, "On Lander's Conjecture for Difference Sets whose
Order is a Power of 2 or 3", Result 1.2 and Theorem 1.3
(https://personal.ntu.edu.sg/bernhard/Publications/pub/lander23.pdf).
For order a power of p>3, a cyclic Sylow p-subgroup is impossible.
For p=2 or 3 and prime-power order, cyclic Sylow forces its order to
equal p. The remaining problem may therefore assume these necessary
restrictions in every prime-power case.
-/

namespace OMA.R_wp_lander_s_conjecture_R1_H1_R1

open OMA.S_wp_lander_s_conjecture

def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (l p t : ℕ),
    IsDifferenceSet D l → 0 < l → l < D.card → 2*D.card ≤ Fintype.card G →
    p.Prime → 3 < p → p ∣ Fintype.card G → 0 < t → D.card-l = p^t →
    ∀ P : Sylow p G, ¬ IsCyclic (P : Subgroup G)

def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (l p t : ℕ),
    IsDifferenceSet D l → 0 < l → l < D.card → 2*D.card ≤ Fintype.card G →
    p.Prime → p ≤ 3 → p ∣ Fintype.card G → 0 < t → D.card-l = p^t →
    ∀ P : Sylow p G, IsCyclic (P : Subgroup G) → Nat.card P = p

def H3 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (l p : ℕ),
    Even (Fintype.card G) → IsDifferenceSet D l →
    0 < l → l < D.card → 2 * D.card ≤ Fintype.card G →
    p.Prime → p ∣ Fintype.card G → p ∣ D.card → p ∣ l →
    4*p ≤ Fintype.card G → IsSquare (D.card-l) →
    ∀ P : Sylow p G,
    (∀ t : ℕ, 0 < t → D.card-l = p^t → p ≤ 3 ∧ Nat.card P = p) →
    ¬ IsCyclic (P : Subgroup G)

theorem main : H1 → H2 → H3 → OMA.R_wp_lander_s_conjecture_R1.H1 := by
  intro h1 h2 h3 G _ _ _ D l p hv hD hl hk hhalf hp hpv hpk hpl h4 hs P hcyc
  apply h3 G D l p hv hD hl hk hhalf hp hpv hpk hpl h4 hs P ?_ hcyc
  intro t ht hpow
  have hple : p ≤ 3 := by
    by_contra hn
    exact h1 G D l p t hD hl hk hhalf hp (by omega) hpv ht hpow P hcyc
  exact ⟨hple, h2 G D l p t hD hl hk hhalf hp hple hpv ht hpow P hcyc⟩

end OMA.R_wp_lander_s_conjecture_R1_H1_R1
