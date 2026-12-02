import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1
import Mathlib.Tactic

-- Reduction wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R1.H2.R1 of step wp-cereceda-s-conjecture-on-the-diameter-of-the-space-of-colorings-of-degenerate-gr.R1.H2
-- Credit: @chenran818

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

/-- Color elimination: from every proper coloring reach one using only the first
d+1 colors, within a quadratic number of single-vertex recolorings. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ A : ℕ, 0 < A ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∀ a : G.Coloring (Fin (d + 2)), ∃ c : G.Coloring (Fin (d + 2)),
        (∀ v, c v ≠ Fin.last (d + 1)) ∧
        (recoloringGraph G (d + 2)).edist a c ≤ (A * n ^ 2 : ℕ)

/-- Spare-color transformation: both initial and final proper colorings avoid
the last color. That color is available as a buffer during the transformation. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ B : ℕ, 0 < B ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G d →
      ∀ a b : G.Coloring (Fin (d + 2)),
        (∀ v, a v ≠ Fin.last (d + 1)) →
        (∀ v, b v ≠ Fin.last (d + 1)) →
        (recoloringGraph G (d + 2)).edist a b ≤ (B * n ^ 2 : ℕ)

theorem main : H1 → H2 → OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1.H2 := by
  intro h₁ h₂ d hd
  obtain ⟨A, hA, h₁⟩ := h₁ d hd
  obtain ⟨B, hB, h₂⟩ := h₂ d hd
  refine ⟨A+B+A, by omega, ?_⟩
  intro n G hG a b
  obtain ⟨c, hc, hac⟩ := h₁ n G hG a
  obtain ⟨e, he, hbe⟩ := h₁ n G hG b
  have hce := h₂ n G hG c e hc he
  have heb : (recoloringGraph G (d+2)).edist e b ≤ (A*n^2 : ℕ) := by
    rwa [SimpleGraph.edist_comm]
  let R := recoloringGraph G (d+2)
  calc
    R.edist a b ≤ R.edist a c + R.edist c b := R.edist_triangle
    _ ≤ R.edist a c + (R.edist c e + R.edist e b) :=
      add_le_add (le_refl _) R.edist_triangle
    _ ≤ ((A*n^2 : ℕ) : ℕ∞) + (((B*n^2 : ℕ) : ℕ∞) + ((A*n^2 : ℕ) : ℕ∞)) :=
      add_le_add hac (add_le_add hce heb)
    _ = ((A+B+A)*n^2 : ℕ) := by push_cast; ring

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1
