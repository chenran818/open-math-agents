import OMAReductions.R_Green62_green_62_R1

-- Credit: @chenran818
namespace OMA.R_Green62_green_62_R1_H2_R1
open Filter Finset

/-- Both coordinate projections of a nonzero multiplicative fiber among
positive representatives below a prime are injective. Consequently the
prime-square subfibers have size at most sqrt(p)+1 each. -/
private theorem square_fibers (p x : ℕ) (hp : p.Prime) (R : Finset ℕ)
    (hR : ∀ a ∈ R, 0 < a ∧ a < p) :
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
    (P.filter fun t => t.1 = t.1.minFac^2).card ≤ p.sqrt+1 ∧
      (P.filter fun t => t.2 = t.2.minFac^2).card ≤ p.sqrt+1 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
  have hmem {t : ℕ × ℕ} (ht : t ∈ P) :
      t.1 ∈ R ∧ t.2 ∈ R ∧ (x : ZMod p) = (t.1 : ZMod p)*t.2 := by
    simpa [P,and_assoc] using ht
  have hnonzero {a : ℕ} (ha : a ∈ R) : (a : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff a p).mp hz
    exact (Nat.not_le_of_lt (hR a ha).2) (Nat.le_of_dvd (hR a ha).1 hd)
  have hcasteq {a b : ℕ} (ha : a ∈ R) (hb : b ∈ R) (he : (a : ZMod p) = (b : ZMod p)) :
      a = b := by
    have h := (ZMod.natCast_eq_natCast_iff a b p).mp he
    change a % p = b % p at h
    rwa [Nat.mod_eq_of_lt (hR a ha).2,Nat.mod_eq_of_lt (hR b hb).2] at h
  have hinj1 {a b : ℕ × ℕ} (ha : a ∈ P) (hb : b ∈ P) (he : a.1 = b.1) : a = b := by
    obtain ⟨ha1,ha2,hea⟩ := hmem ha
    obtain ⟨hb1,hb2,heb⟩ := hmem hb
    have hh := hea.symm.trans heb
    have hh' : (b.1 : ZMod p)*a.2 = (b.1 : ZMod p)*b.2 := by simpa [he] using hh
    exact Prod.ext he (hcasteq ha2 hb2 (mul_left_cancel₀ (hnonzero hb1) hh'))
  have hinj2 {a b : ℕ × ℕ} (ha : a ∈ P) (hb : b ∈ P) (he : a.2 = b.2) : a = b := by
    obtain ⟨ha1,ha2,hea⟩ := hmem ha
    obtain ⟨hb1,hb2,heb⟩ := hmem hb
    have hh := hea.symm.trans heb
    have hh' : (a.1 : ZMod p)*b.2 = (b.1 : ZMod p)*b.2 := by simpa [he] using hh
    exact Prod.ext (hcasteq ha1 hb1 (mul_right_cancel₀ (hnonzero hb2) hh')) he
  have hs1 : (P.filter fun t => t.1 = t.1.minFac^2).card ≤ (Finset.range (p.sqrt+1)).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ => t.1.minFac)
    · intro t ht
      change t ∈ P.filter (fun t => t.1 = t.1.minFac^2) at ht
      obtain ⟨htP,hsq⟩ := mem_filter.mp ht
      change t.1.minFac ∈ Finset.range (p.sqrt+1)
      apply mem_range.mpr
      have hle : t.1.minFac ≤ p.sqrt := Nat.le_sqrt.mpr (by
        rw [←pow_two,←hsq]
        exact (hR _ (hmem htP).1).2.le)
      omega
    · intro a ha b hb he
      change a ∈ P.filter (fun t => t.1 = t.1.minFac^2) at ha
      change b ∈ P.filter (fun t => t.1 = t.1.minFac^2) at hb
      obtain ⟨haP,haS⟩ := mem_filter.mp ha
      obtain ⟨hbP,hbS⟩ := mem_filter.mp hb
      exact hinj1 haP hbP (haS.trans (congrArg (fun q : ℕ => q^2) he) |>.trans hbS.symm)
  have hs2 : (P.filter fun t => t.2 = t.2.minFac^2).card ≤ (Finset.range (p.sqrt+1)).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ => t.2.minFac)
    · intro t ht
      change t ∈ P.filter (fun t => t.2 = t.2.minFac^2) at ht
      obtain ⟨htP,hsq⟩ := mem_filter.mp ht
      change t.2.minFac ∈ Finset.range (p.sqrt+1)
      apply mem_range.mpr
      have hle : t.2.minFac ≤ p.sqrt := Nat.le_sqrt.mpr (by
        rw [←pow_two,←hsq]
        exact (hR _ (hmem htP).2.1).2.le)
      omega
    · intro a ha b hb he
      change a ∈ P.filter (fun t => t.2 = t.2.minFac^2) at ha
      change b ∈ P.filter (fun t => t.2 = t.2.minFac^2) at hb
      obtain ⟨haP,haS⟩ := mem_filter.mp ha
      obtain ⟨hbP,hbS⟩ := mem_filter.mp hb
      exact hinj2 haP hbP (haS.trans (congrArg (fun q : ℕ => q^2) he) |>.trans hbS.symm)
  exact ⟨by simpa using hs1,by simpa using hs2⟩

/-- A coarse eventual density estimate, implied by the prime number theorem.
It makes the total allowance for square coordinates at most 1/100. -/
def H1 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    let R := (Finset.range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
    200*(p-1)*(p.sqrt+1) ≤ R.card^2

/-- Distinct-prime-factor rough semiprimes times primes (triple products). -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let R := (Finset.range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
    let A := P.filter fun t => (t.1/t.1.minFac).Prime ∧
      t.1 ≠ t.1.minFac^2 ∧ t.2.Prime
    100*((p-1)*A.card) ≤ 26*R.card^2

/-- Distinct-prime-factor rough semiprimes times distinct-prime-factor
rough semiprimes (quadruple products). -/
def H3 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1 ≤ x ∧ x < p →
    let R := (Finset.range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
    let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
    let B := P.filter fun t => (t.1/t.1.minFac).Prime ∧
      t.1 ≠ t.1.minFac^2 ∧ (t.2/t.2.minFac).Prime ∧ t.2 ≠ t.2.minFac^2
    100*((p-1)*B.card) ≤ 18*R.card^2

theorem main : H1 → H2 → H3 → OMA.R_Green62_green_62_R1.H2 := by
  intro hdensity htriple hquad
  filter_upwards [hdensity,htriple,hquad] with p hD hT hQ
  intro hp x hx
  let R := (Finset.range p).filter fun a => 2 ≤ a ∧ p < a.minFac^3
  let P := (R ×ˢ R).filter fun t => (x : ZMod p) = (t.1 : ZMod p)*t.2
  let C := P.filter fun t => (t.1/t.1.minFac).Prime
  let A := P.filter fun t => (t.1/t.1.minFac).Prime ∧ t.1 ≠ t.1.minFac^2 ∧ t.2.Prime
  let B := P.filter fun t => (t.1/t.1.minFac).Prime ∧ t.1 ≠ t.1.minFac^2 ∧
     (t.2/t.2.minFac).Prime ∧ t.2 ≠ t.2.minFac^2
  let Q₁ := P.filter fun t => t.1 = t.1.minFac^2
  let Q₂ := P.filter fun t => t.2 = t.2.minFac^2
  have hR {a : ℕ} (ha : a ∈ R) : a < p ∧ 2 ≤ a ∧ p < a.minFac^3 := by simpa [R] using ha
  obtain ⟨hQ₁,hQ₂⟩ := square_fibers p x hp R (fun a ha => ⟨by have := (hR ha).2.1; omega,(hR ha).1⟩)
  change Q₁.card ≤ p.sqrt+1 at hQ₁
  change Q₂.card ≤ p.sqrt+1 at hQ₂
  have hc : C ⊆ A ∪ B ∪ Q₁ ∪ Q₂ := by
    intro t ht
    obtain ⟨htP,hsemi⟩ := mem_filter.mp ht
    by_cases hs1 : t.1 = t.1.minFac^2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨htP,hs1⟩))
    by_cases hs2 : t.2 = t.2.minFac^2
    · exact mem_union_right _ (mem_filter.mpr ⟨htP,hs2⟩)
    by_cases hprime : t.2.Prime
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨htP,hsemi,hs1,hprime⟩)))
    · have htR : t.2 ∈ R := (mem_product.mp ((mem_filter.mp htP).1)).2
      obtain ⟨hlt,htwo,hcube⟩ := hR htR
      have hsem2 := OMA.R_Green62_green_62_R1.twoFactors_of_composite hlt htwo hcube hprime
      exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨htP,hsemi,hs1,hsem2,hs2⟩)))
  have hcard := (card_le_card hc).trans (card_union_le _ _)
  have hcard' : C.card ≤ A.card+B.card+Q₁.card+Q₂.card := by
    have h1 := card_union_le (A ∪ B) Q₁
    have h2 := card_union_le A B
    omega
  have hhD : 200*(p-1)*(p.sqrt+1) ≤ R.card^2 := hD hp
  have hhA : 100*((p-1)*A.card) ≤ 26*R.card^2 := hT hp x hx
  have hhB : 100*((p-1)*B.card) ≤ 18*R.card^2 := hQ hp x hx
  have hsq : 100*((p-1)*(Q₁.card+Q₂.card)) ≤ R.card^2 := by
    have hg : Q₁.card+Q₂.card ≤ 2*(p.sqrt+1) := by omega
    calc
      _ ≤ 100*((p-1)*(2*(p.sqrt+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hg)
      _ = 200*(p-1)*(p.sqrt+1) := by ring
      _ ≤ _ := hhD
  have hsum : 100*((p-1)*C.card) ≤ 45*R.card^2 := calc
    _ ≤ 100*((p-1)*(A.card+B.card+Q₁.card+Q₂.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard')
    _ = 100*((p-1)*A.card)+100*((p-1)*B.card)+100*((p-1)*(Q₁.card+Q₂.card)) := by ring
    _ ≤ 45*R.card^2 := by omega
  change 20*((p-1)*C.card) ≤ 9*R.card^2
  omega

end OMA.R_Green62_green_62_R1_H2_R1
