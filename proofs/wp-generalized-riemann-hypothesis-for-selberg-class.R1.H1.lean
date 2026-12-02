import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open OMA.S_wp_generalized_riemann_hypothesis_for_selberg_class
open Complex

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro hr a F hSel s hs0 hs1 hz
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hg
  · obtain ⟨k, Q, lam, μ, ω, hQ, hlam, hμ, hω, hfe⟩ := hSel.2.2.2.1
    let w : ℂ := 1 - starRingEnd ℂ s
    have hwre : w.re = 1 - s.re := by simp [w]
    have hw0 : 0 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hw2 : 1 / 2 < w.re := by linarith
    have hF : F w ≠ 0 := hr a F hSel w hw2 hw1
    have hpow : (Q : ℂ) ^ w ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hQ.ne'))
    have hΓ : (∏ i, Gamma (lam i * w + μ i)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      apply Gamma_ne_zero_of_re_pos
      simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      exact add_pos_of_pos_of_nonneg (mul_pos (hlam i) hw0) (hμ i)
    have hωne : ω ≠ 0 := by
      intro h
      simp [h] at hω
    have hcompleted : (Q : ℂ) ^ w * (∏ i, Gamma (lam i * w + μ i)) * F w ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpow hΓ) hF
    have heq := hfe s hs0 hs1
    change (Q : ℂ) ^ s * (∏ i, Gamma (lam i * s + μ i)) * F s =
      ω * starRingEnd ℂ ((Q : ℂ) ^ w * (∏ i, Gamma (lam i * w + μ i)) * F w) at heq
    rw [hz, mul_zero] at heq
    exact (mul_ne_zero hωne ((map_ne_zero (starRingEnd ℂ)).2 hcompleted)) heq.symm
  · exact (hr a F hSel s hg hs1) hz
