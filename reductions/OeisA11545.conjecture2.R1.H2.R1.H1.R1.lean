import OMAReductions.R_OeisA11545_conjecture2_R1_H2_R1

-- Reduction OeisA11545.conjecture2.R1.H2.R1.H1.R1 of step OeisA11545.conjecture2.R1.H2.R1.H1
-- Credit: @chenran818

namespace OMA.R_OeisA11545_conjecture2_R1_H2_R1_H1_R1

open Real

private lemma den_large (q : ℚ) (hl : (31.415 : ℝ) < q) (hu : (q : ℝ) < 31.418) :
    6 ≤ q.den := by
  have hdpos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hl hu
  have hl' := (lt_div_iff₀ hdpos).mp hl
  have hu' := (div_lt_iff₀ hdpos).mp hu
  have hfloor := Int.floor_lt.mpr hl'
  have hceil := Int.le_floor.mpr hu'.le
  by_contra! h
  have hp := q.den_pos
  generalize he : q.den = d at h hp hfloor hceil
  interval_cases d <;> norm_num at hfloor hceil <;> omega

private lemma scale_to_cf (M : ℕ) (hm : 10 ≤ M) (j : ℤ) (δ : ℝ)
    (heδ : δ = 10*(M:ℝ)*(j:ℝ) - π*(10*(M:ℝ))^2)
    (hl : 0 < δ) (hu : δ < 2) :
    ∃ t : ℕ, 10*π < (Real.convergent (10*π) t : ℝ) ∧
      6 ≤ (Real.convergent (10*π) t).den ∧ (Real.convergent (10*π) t).den ∣ M := by
  have hmR : (10 : ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < M := by linarith
  let q : ℚ := Rat.divInt j (M : ℤ)
  have hq : (q : ℝ) = (j : ℝ) / (M : ℝ) := by dsimp only [q]; rw [Rat.cast_divInt]; push_cast; rfl
  have he : (q : ℝ) - 10*π = δ / (10*(M:ℝ)^2) := by
    rw [hq, heδ]
    field_simp
  have hqb : 0 < (q : ℝ) - 10*π := by rw [he]; positivity
  have hqdiv : (q : ℝ) - 10*π < 1/(2*(M:ℝ)^2) := by
    rw [he]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_pos (sub_pos.mpr hu) (sq_pos_of_pos hm0), sq_pos_of_pos hm0]
  have hqdd : q.den ∣ M := Int.natCast_dvd_natCast.mp (Rat.den_dvd j (M:ℤ))
  have hqden : (q.den : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < M) hqdd
  have hdpos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hqbound : |10*π-(q:ℝ)| < 1/(2*(q.den:ℝ)^2) := by
    rw [abs_of_nonpos (by linarith : 10*π-(q:ℝ) ≤ 0), neg_sub]
    apply lt_of_lt_of_le hqdiv
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hsmall : (q:ℝ)-10*π < 0.002 := by
    rw [he]
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg ((M:ℝ)-10)]
  have hden := den_large q (by linarith [Real.pi_gt_d20]) (by linarith [Real.pi_lt_d20])
  obtain ⟨t, ht⟩ := Real.exists_rat_eq_convergent hqbound
  exact ⟨t, ht ▸ (show 10*π < (q:ℝ) from by linarith), ht ▸ hden, ht ▸ hqdd⟩

private lemma split_pow_ten {D e : ℕ} (hd : D ∣ 10^e) :
    ∃ a b : ℕ, D=2^a*5^b := by
  rw [show (10:ℕ)=2*5 by decide, mul_pow] at hd
  obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a,ha,hua⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hu
  obtain ⟨b,hb,hvb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hv
  exact ⟨a,b,by rw [←he,hua,hvb]⟩

-- Exclude upper convergents of 10π with positive power-of-ten denominators.
def H1 : Prop := ∀ t a : ℕ, 0 < a →
  10*π < (Real.convergent (10*π) t : ℝ) →
  (Real.convergent (10*π) t).den ≠ 10^a

-- Exclude upper convergents with unbalanced 2,5-smooth denominators ≥ 6.
def H2 : Prop := ∀ t a b : ℕ, a ≠ b → 6 ≤ 2^a*5^b →
  10*π < (Real.convergent (10*π) t : ℝ) →
  (Real.convergent (10*π) t).den ≠ 2^a*5^b

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold OMA.R_OeisA11545_conjecture2_R1_H2_R1.H1
  intro n hn
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  dsimp only
  set m : ℤ := 10^(e+1)
  set j : ℤ := ⌊π*(m:ℝ)⌋+1
  set δ : ℝ := (m:ℝ)*(j:ℝ)-π*(m:ℝ)^2
  intro hl
  by_contra! hu
  have hupper : δ < 2 := by
    have hp : 0 ≤ (280:ℝ)/(1000*(m:ℝ)^2) := by positivity
    linarith [Real.pi_lt_four]
  let M : ℕ := 10^e
  have hM : 10 ≤ M := by
    change 10 ≤ 10^e
    calc
      10 = (10:ℕ)^1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : (m:ℝ)=10*(M:ℝ) := by
    dsimp [m,M]
    push_cast
    rw [pow_succ']
  have hδ : δ=10*(M:ℝ)*(j:ℝ)-π*(10*(M:ℝ))^2 := by rw [←hm]
  obtain ⟨t, ht, hd6, hd⟩ := scale_to_cf M hM j δ hδ (by linarith) hupper
  obtain ⟨a,b,hab⟩ := split_pow_ten hd
  by_cases he : a=b
  · subst b
    have hp : (Real.convergent (10*π) t).den = 10^a := by rw [hab, ←mul_pow]; norm_num
    have ha : 0 < a := by
      by_contra! hn
      have : a=0 := by omega
      simp [this] at hp
      omega
    exact h1 t a ha ht hp
  · exact h2 t a b he (hab ▸ hd6) ht hab

end OMA.R_OeisA11545_conjecture2_R1_H2_R1_H1_R1
