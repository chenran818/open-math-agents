import OMAStatements.S_mse_2076778

open OMA.S_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  let L : ℤ × ℤ → ℤ × ℤ := fun p => (2 * p.1 - p.2, p.1 + 2 * p.2)
  have hL_inj : Function.Injective L := by
    intro p q h
    have h1 : 2 * p.1 - p.2 = 2 * q.1 - q.2 := by simpa [L] using congrArg Prod.fst h
    have h2 : p.1 + 2 * p.2 = q.1 + 2 * q.2 := by simpa [L] using congrArg Prod.snd h
    have hx : p.1 = q.1 := by omega
    have hy : p.2 = q.2 := by omega
    exact Prod.ext hx hy
  have hL_range : ∀ p : ℤ × ℤ, (∃ q : ℤ × ℤ, L q = p) ↔ (5 : ℤ) ∣ 2 * p.1 + p.2 := by
    intro p
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, by simp only [L]; ring⟩
    · intro h5
      obtain ⟨t, ht⟩ := h5
      refine ⟨(t, 2 * t - p.1), ?_⟩
      rw [Prod.ext_iff]
      constructor <;> simp only [L] <;> omega
  have hcoset : ∀ r r' : Fin 5, r ≠ r' →
      ¬ (5 : ℤ) ∣ 2 * ((cell r).1 - (cell r').1) + ((cell r).2 - (cell r').2) := by
    decide
  have hex : ∃ r : Fin 5, (5 : ℤ) ∣ 2 * (x - (cell r).1) + (y - (cell r).2) := by
    have key : ∀ a b : ZMod 5, ∃ r : Fin 5,
        ((2 * (cell r).1 + (cell r).2 : ℤ) : ZMod 5) = 2 * a + b := by decide
    obtain ⟨r, hr⟩ := key (x : ZMod 5) (y : ZMod 5)
    refine ⟨r, ?_⟩
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_
    have hcast : ((2 * (x - (cell r).1) + (y - (cell r).2) : ℤ) : ZMod 5)
        = (2 * (x : ZMod 5) + (y : ZMod 5)) - ((2 * (cell r).1 + (cell r).2 : ℤ) : ZMod 5) := by
      push_cast
      ring
    rw [hcast, hr]
    ring
  obtain ⟨r, hdvd⟩ := hex
  obtain ⟨q, hq⟩ := (hL_range (x - (cell r).1, y - (cell r).2)).2 hdvd
  have hplace0 : place r q.1 q.2 = (x, y) := by
    have h1 : 2 * q.1 - q.2 = x - (cell r).1 := by simpa [L] using congrArg Prod.fst hq
    have h2 : q.1 + 2 * q.2 = y - (cell r).2 := by simpa [L] using congrArg Prod.snd hq
    simp only [place]
    ext <;> simp only [] <;> omega
  refine ⟨(r, q.1, q.2), hplace0, ?_⟩
  · rintro ⟨r', i', j'⟩ hz
    have heq : (place r' i' j') = place r q.1 q.2 := by rw [hz, ← hplace0]
    have h1 : (cell r').1 + 2 * i' - j' = (cell r).1 + 2 * q.1 - q.2 := by
      simpa [place] using congrArg Prod.fst heq
    have h2 : (cell r').2 + i' + 2 * j' = (cell r).2 + q.1 + 2 * q.2 := by
      simpa [place] using congrArg Prod.snd heq
    have hLq : L (i' - q.1, j' - q.2) = ((cell r).1 - (cell r').1, (cell r).2 - (cell r').2) := by
      ext <;> simp only [L] <;> omega
    have hdvd2 : (5 : ℤ) ∣ 2 * ((cell r).1 - (cell r').1) + ((cell r).2 - (cell r').2) := by
      exact (hL_range ((cell r).1 - (cell r').1, (cell r).2 - (cell r').2)).1
        ⟨(i' - q.1, j' - q.2), hLq⟩
    have hrr : r' = r := by
      by_contra hne
      exact hcoset r r' (Ne.symm hne) (by convert hdvd2 using 2)
    subst hrr
    have hL0 : L (i' - q.1, j' - q.2) = L (0, 0) := by
      rw [hLq]
      simp [L]
    have hpair := hL_inj hL0
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨hi, hj⟩ := hpair
    have hii : i' = q.1 := by omega
    have hjj : j' = q.2 := by omega
    subst hii; subst hjj
    rfl
