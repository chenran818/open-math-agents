import OMAStatements.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  haveI : Fintype G := Fintype.ofFinite G
  constructor
  · by_cases hcyc : ∃ g : G, orderOf g = 4
    · exact Or.inl (hcyc.elim fun g hg => isCyclic_of_orderOf_eq_card g (by rw [hg, h]))
    · have hexp_le : Monoid.exponent G ≤ 2 := by
        apply Monoid.exponent_min' 2 (by norm_num)
        intro g
        have hdvd : orderOf g ∣ 4 := by
          have hcard : Fintype.card G = 4 := by rw [← Nat.card_eq_fintype_card]; exact h
          simpa [hcard] using orderOf_dvd_card (x := g)
        have hne4 : orderOf g ≠ 4 := fun h4 => hcyc ⟨g, h4⟩
        have hdvd2 : orderOf g ∣ 2 := by
          have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
          have hp : 0 < orderOf g := orderOf_pos g
          interval_cases h : orderOf g
          · exact one_dvd 2
          · exact dvd_rfl
          · norm_num at hdvd
          · exact absurd rfl hne4
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hexp_ne1 : Monoid.exponent G ≠ 1 := by
        intro h1
        have hall : ∀ g : G, g = 1 := by
          intro g
          have h2 := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (by rw [h1]) g
          simpa using h2
        have : Nat.card G = 1 := by
          rw [Nat.card_eq_one_iff_unique]
          exact ⟨⟨fun a b => by rw [hall a, hall b]⟩, ⟨1⟩⟩
        omega
      have hexp : Monoid.exponent G = 2 := by
        have := Monoid.exponent_ne_zero_of_finite (G := G)
        omega
      exact Or.inr ⟨h, hexp⟩
  · rintro ⟨hcyc, hKF⟩
    have h1 : Monoid.exponent G = 4 := by
      rw [IsCyclic.exponent_eq_card, h]
    have h2' : Monoid.exponent G = 2 := hKF.exponent_two
    omega
