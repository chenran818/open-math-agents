import OMAReductions.R_oeis_a263979_R1_H2_R1_H2_R1

-- Credit: @chenran818
/-!
# Radial moment via explicit primes in arithmetic progressions

Use eighteen disjoint intervals ((21+i)Y/20,(22+i)Y/20], 0≤i<18.
Bennett–Martin–O'Bryant–Rechnitzer, Explicit bounds for primes in
arithmetic progressions, Theorem 1.2, supplies the Chebyshev interval
lower bound in residue class 1 modulo 4, with ample margin.
It suffices to certify a finite lower-rectangle bound on the radial
weight. For illustration, numerical lower weights on these bins are
0,.2,.6,1,1.5,1.8,2.1,2.1,1.8,1.5,1.2,.9,.6,.4,.2,.1,0,0,
whose sum is 16; the analytic certification is H2. The last hypothesis
is ordinary positivity on the annulus, permitting all other terms to
be discarded. No contour shift or zero-free rectangle is needed.
-/

namespace OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R2

open Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ Y : ℝ, 10^35 ≤ Y → ∀ i : Fin 18,
    (49/2000:ℝ)*Y ≤
      ∑ p ∈ (Icc 2 ⌊2*Y⌋₊).filter (fun p : ℕ => p.Prime ∧ p%4=1 ∧
        (21+(i.val:ℝ))*Y/20 < p ∧ (p:ℝ) ≤ (22+(i.val:ℝ))*Y/20),
        Real.log p

def H2 : Prop :=
  ∃ w : Fin 18 → ℝ, (∀ i, 0 ≤ w i) ∧ (747/1000:ℝ) ≤ (49/1000)*∑ i, w i ∧
    ∀ i : Fin 18, ∀ Y x : ℝ, 10^35 ≤ Y →
      (21+(i.val:ℝ))*Y/20 < x → x ≤ (22+(i.val:ℝ))*Y/20 →
      let h := Real.log 2/2
      let b : ℝ := 13/2
      let D := (b*Real.cosh b-Real.sinh b)/b^3
      let ρ := 1-(Real.log (x/(Real.sqrt 2*Y))/h)^2
      let disk := ρ * ∑' k : ℕ, ((b^2/4)*ρ)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
      w i ≤ Y*(disk/(4*h*D)/x)

def H3 : Prop :=
  ∀ Y x : ℝ, 10^35 ≤ Y → Y < x → x < 2*Y →
    let h := Real.log 2/2
    let b : ℝ := 13/2
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    let ρ := 1-(Real.log (x/(Real.sqrt 2*Y))/h)^2
    let disk := ρ * ∑' k : ℕ, ((b^2/4)*ρ)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
    0 ≤ disk/(4*h*D)/x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R1_H2_R1_H2_R1.H2 := by
  intro hprime hrect hpos _hz Y hY
  obtain ⟨w,hw,hsum,hweight⟩ := hrect
  have hY0 : 0 < Y := by positivity
  let h := Real.log 2/2
  let b : ℝ := 13/2
  let D := (b*Real.cosh b-Real.sinh b)/b^3
  let ρ (x : ℝ) := 1-(Real.log (x/(Real.sqrt 2*Y))/h)^2
  let disk (r : ℝ) := r * ∑' k : ℕ, ((b^2/4)*r)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))
  let A := ((Icc 2 ⌊2*Y⌋₊) ×ˢ (Icc 1 ⌊2*Y⌋₊)).filter fun e : ℕ×ℕ =>
    e.1.Prime ∧ Y<(e.1:ℝ)^e.2 ∧ (e.1:ℝ)^e.2<2*Y
  let W (e : ℕ×ℕ) : ℝ :=
    (disk (ρ (e.1^e.2:ℕ))/(4*h*D)/(e.1:ℝ)^e.2)*Real.log e.1 *
      (if e.1=2 then 1 else if e.1%4=1 then 2 else if Even e.2 then 2 else 0)
  change 747/1000 ≤ ∑ e ∈ A, W e
  let P (i : Fin 18) := (Icc 2 ⌊2*Y⌋₊).filter (fun p : ℕ => p.Prime ∧ p%4=1 ∧
    (21+(i.val:ℝ))*Y/20 < p ∧ (p:ℝ) ≤ (22+(i.val:ℝ))*Y/20)
  let emb : ℕ ↪ ℕ×ℕ := ⟨fun p => (p,1), fun _ _ e => congrArg Prod.fst e⟩
  let B (i : Fin 18) := (P i).map emb
  have Bsub (i : Fin 18) : B i ⊆ A := by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_map.mp he
    have hp' := mem_filter.mp hp
    have hi : (i.val:ℝ) < 18 := by exact_mod_cast i.isLt
    have hi0 : (0:ℝ) ≤ i.val := by positivity
    have hlo : Y < (p:ℝ) := by
      have hm := mul_nonneg hi0 hY0.le
      linarith only [hp'.2.2.2.1,hm,hY0]
    have hhi : (p:ℝ) < 2*Y := by
      have hm := mul_pos (show (0:ℝ)<18-i.val by linarith) hY0
      nlinarith only [hp'.2.2.2.2,hm,hY0]
    have hf : 1 ≤ ⌊2*Y⌋₊ := Nat.le_floor (by push_cast; linarith)
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hp'.1,mem_Icc.mpr ⟨le_rfl,hf⟩⟩,hp'.2.1,?_,?_⟩
    · change Y < (p:ℝ)^1
      simpa using hlo
    · change (p:ℝ)^1 < 2*Y
      simpa using hhi
  have Bdis : (↑(univ : Finset (Fin 18)) : Set (Fin 18)).PairwiseDisjoint B := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro e ei ej
    obtain ⟨p,hp,hep⟩ := mem_map.mp ei
    obtain ⟨q,hq,heq⟩ := mem_map.mp ej
    have hpeq : p=q := emb.injective (hep.trans heq.symm)
    subst q
    have hpi := (mem_filter.mp hp).2.2.2
    have hpj := (mem_filter.mp hq).2.2.2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hlt)
      have hm := mul_le_mul_of_nonneg_right hh hY0.le
      nlinarith only [hm,hpi.2,hpj.1]
    · have hh : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (Nat.succ_le_of_lt hgt)
      have hm := mul_le_mul_of_nonneg_right hh hY0.le
      nlinarith only [hm,hpj.2,hpi.1]
  have Wnon : ∀ e ∈ A, 0 ≤ W e := by
    intro e he
    have he' := (mem_filter.mp he).2
    have hh := hpos Y ((e.1:ℝ)^e.2) hY he'.2.1 he'.2.2
    dsimp only at hh
    have hrad : 0 ≤ disk (ρ (e.1^e.2:ℕ))/(4*h*D)/(e.1:ℝ)^e.2 := by
      rw [show ((e.1^e.2:ℕ):ℝ) = (e.1:ℝ)^e.2 by exact Nat.cast_pow e.1 e.2]
      exact hh
    have hlog : 0 ≤ Real.log (e.1:ℝ) := Real.log_nonneg (by exact_mod_cast he'.1.one_lt.le)
    unfold W
    apply mul_nonneg (mul_nonneg hrad hlog)
    split_ifs <;> norm_num
  have each (i : Fin 18) : (49/1000:ℝ)*w i ≤ ∑ e ∈ B i, W e := by
    have Hθ : (49/2000:ℝ)*Y ≤ ∑ p ∈ P i, Real.log p := hprime Y hY i
    have hh : (49/1000:ℝ)*w i ≤ (2*w i/Y)*(∑ p ∈ P i, Real.log p) := by
      have t := mul_le_mul_of_nonneg_left Hθ (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hw i)) hY0.le)
      calc
        (49/1000:ℝ)*w i = (2*w i/Y)*((49/2000:ℝ)*Y) := by field_simp; ring
        _ ≤ _ := t
    apply hh.trans
    rw [mul_sum, show B i = (P i).map emb by rfl, sum_map]
    apply sum_le_sum
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have hwt := hweight i Y p hY hp'.2.2.1 hp'.2.2.2
    dsimp only at hwt
    have hwt' : w i / Y ≤ disk (ρ p)/(4*h*D)/(p:ℝ) := (div_le_iff₀ hY0).mpr (by
      rw [mul_comm]
      exact hwt)
    have hlog : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp'.1.one_lt.le)
    have hn2 : p ≠ 2 := by omega
    change (2*w i/Y)*Real.log p ≤
      (disk (ρ (p^1:ℕ))/(4*h*D)/(p:ℝ)^1)*Real.log p *
        (if p=2 then 1 else if p%4=1 then 2 else if Even 1 then 2 else 0)
    have hpone : (p^1:ℕ) = p := by simp
    rw [hpone]
    simp only [pow_one, hn2, if_false, hp'.2.1, if_true]
    have hmul := mul_le_mul_of_nonneg_right hwt' hlog
    calc
      (2*w i/Y)*Real.log p = 2*(w i/Y*Real.log p) := by ring
      _ ≤ _ := by linarith
  calc
    (747/1000:ℝ) ≤ (49/1000)*∑ i, w i := hsum
    _ = ∑ i, (49/1000:ℝ)*w i := by rw [mul_sum]
    _ ≤ ∑ i, ∑ e ∈ B i, W e := sum_le_sum (fun i _ => each i)
    _ = ∑ e ∈ univ.biUnion B, W e := (sum_biUnion Bdis).symm
    _ ≤ ∑ e ∈ A, W e := sum_le_sum_of_subset_of_nonneg
      (by intro e he; obtain ⟨i,_,hi⟩ := mem_biUnion.mp he; exact Bsub i hi)
      (fun e he _ => Wnon e he)

end OMA.R_oeis_a263979_R1_H2_R1_H2_R1_H2_R2
