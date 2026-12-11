import OMAStatements.S_mo_342444

theorem OMA.solution : type_of% @OMA.S_mo_342444.main := by
  intro S h0 hsym hprop
  classical
  by_cases htriv : S = {0}
  · refine ⟨0, 0, ?_⟩
    intro x
    rw [htriv]
    constructor
    · intro hx
      simp only [Finset.mem_singleton] at hx
      exact ⟨0, by norm_num, by rw [hx]; ring⟩
    · rintro ⟨k, hk, rfl⟩
      have hk0 : k = 0 := by
        rw [abs_le] at hk
        omega
      simp [hk0]
  · have hne : S.Nonempty := ⟨0, h0⟩
    set M : ℤ := S.max' hne with hMdef
    have hMmem : M ∈ S := by simpa [hMdef] using Finset.max'_mem S hne
    have hMge : ∀ x ∈ S, x ≤ M := fun x hx => by simpa [hMdef] using Finset.le_max' (s := S) x hx
    have hMpos : 0 < M := by
      rcases lt_or_eq_of_le (hMge 0 h0) with h | h
      · exact h
      · exfalso
        apply htriv
        ext x
        constructor
        · intro hx
          have hx0 : x ≤ 0 := by
            have := hMge x hx
            omega
          have hnx : -x ∈ S := hsym x hx
          have hnx0 : -x ≤ 0 := by
            have := hMge (-x) hnx
            omega
          simp only [Finset.mem_singleton]
          omega
        · intro hx
          simp only [Finset.mem_singleton] at hx
          rw [hx]; exact h0
    -- minimal positive element
    have hnePos : (S.filter (fun x => 0 < x)).Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hMmem, hMpos⟩⟩
    set g : ℤ := (S.filter (fun x => 0 < x)).min' hnePos with hgdef
    have hgmem : g ∈ S.filter (fun x => 0 < x) := Finset.min'_mem _ hnePos
    have hgS : g ∈ S := (Finset.mem_filter.mp hgmem).1
    have hgpos : 0 < g := (Finset.mem_filter.mp hgmem).2
    have hgle : ∀ x ∈ S, 0 < x → g ≤ x := by
      intro x hx hxpos
      exact by simpa [hgdef] using Finset.min'_le (S.filter (fun x => 0 < x)) x (Finset.mem_filter.mpr ⟨hx, hxpos⟩)
    -- reflection lemma: M - x in S for 0 <= x in S
    have hrefl : ∀ x ∈ S, 0 ≤ x → M - x ∈ S := by
      intro x hx hx0
      have hMlow : ∀ y ∈ S, -M ≤ y := by
        intro y hy
        have := hMge (-y) (hsym y hy)
        omega
      rcases lt_or_eq_of_le hx0 with hxpos | hx0'
      · have hnegM : -M ∈ S := hsym M hMmem
        have h2M : -M - M ∉ S := by
          intro hmem
          have := hMlow (-M - M) hmem
          omega
        have hxM : x - -M ∉ S := by
          intro hmem
          have := hMge (x - -M) hmem
          omega
        rcases hprop x hx M hMmem (-M) hnegM with h | h | h
        · exact h
        · exact absurd h h2M
        · exact absurd h hxM
      · rw [← hx0']
        simpa using hMmem
    -- difference lemma
    have hdiff : ∀ x ∈ S, 0 < x → ∀ y ∈ S, 0 < y → x - y ∈ S := by
      intro x hx hxpos y hy hypos
      have hnegx : -x ∈ S := hsym x hx
      have hnegy : -y ∈ S := hsym y hy
      have hMlow : ∀ z ∈ S, -M ≤ z := by
        intro z hz
        have := hMge (-z) (hsym z hz)
        omega
      have hM2 : M + y ∉ S := by
        intro hmem
        have := hMge (M + y) hmem
        omega
      have hM3 : -x - M ∉ S := by
        intro hmem
        have := hMlow (-x - M) hmem
        omega
      rcases hprop (-x) hnegx (-y) hnegy M hMmem with h | h | h
      · have : -y - -x = x - y := by ring
        rwa [this] at h
      · exact absurd (by simpa using h) hM2
      · exact absurd h hM3
    -- every positive element is a multiple of g
    have aux : ∀ m : ℕ, ((m : ℤ) ∈ S) → 0 < m → ∃ k : ℤ, 0 ≤ k ∧ (m : ℤ) = k * g := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro hmS hmpos
        have hmZpos : (0:ℤ) < (m:ℤ) := by exact_mod_cast hmpos
        rcases lt_trichotomy (m:ℤ) g with hlt | heq | hgt
        · have := hgle (m:ℤ) hmS hmZpos
          omega
        · exact ⟨1, by norm_num, by rw [heq]; ring⟩
        · have hgcast : (g.toNat : ℤ) = g := Int.toNat_of_nonneg (le_of_lt hgpos)
          have hgto : g.toNat < m := by
            have : (g.toNat : ℤ) < (m:ℤ) := by rw [hgcast]; exact hgt
            exact_mod_cast this
          have hmemS : ((m - g.toNat : ℕ) : ℤ) ∈ S := by
            have hcast : ((m - g.toNat : ℕ) : ℤ) = (m:ℤ) - g := by
              rw [Nat.cast_sub (le_of_lt hgto), hgcast]
            rw [hcast]
            exact hdiff (m:ℤ) hmS hmZpos g hgS hgpos
          have hpos' : 0 < m - g.toNat := by omega
          obtain ⟨k, hk0, hkx⟩ := ihm (m - g.toNat) (by omega) hmemS hpos'
          refine ⟨k + 1, by omega, ?_⟩
          have hsplit : (m:ℤ) = ((m - g.toNat : ℕ) : ℤ) + g := by
            rw [Nat.cast_sub (le_of_lt hgto), hgcast]
            ring
          rw [hsplit, hkx]
          ring
    have hdiv : ∀ x ∈ S, 0 < x → ∃ k : ℤ, 0 ≤ k ∧ x = k * g := by
      intro x hxS hxpos
      have hx' : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg (le_of_lt hxpos)
      have h := aux x.toNat (by rw [hx']; exact hxS) (by omega)
      obtain ⟨k, hk0, hkx⟩ := h
      exact ⟨k, hk0, by rw [← hx']; exact hkx⟩
    obtain ⟨K, hK0, hMK⟩ := hdiv M hMmem hMpos
    have hK1 : 1 ≤ K := by
      rcases eq_or_lt_of_le hK0 with h | h
      · exfalso
        rw [← h] at hMK
        simp at hMK
        omega
      · exact h
    -- downward closure: all multiples of g from K down to 0 are in S
    have hdown : ∀ d : ℕ, ((d:ℤ) ≤ K) → (K - d) * g ∈ S := by
      intro d
      induction d with
      | zero =>
        intro _
        have : (K - (0:ℕ)) * g = M := by push_cast; rw [hMK]; ring
        rw [this]
        exact hMmem
      | succ d ih =>
        intro hd
        have hdle : ((d:ℤ) ≤ K) := by
          have : ((d:ℕ):ℤ) ≤ ((d+1:ℕ):ℤ) := by push_cast; omega
          omega
        have hmem := ih hdle
        have hstep : (K - ((d+1:ℕ) : ℤ)) * g = (K - (d:ℤ)) * g - g := by push_cast; ring
        rw [hstep]
        apply hdiff ((K - (d:ℤ)) * g) hmem _ g hgS hgpos
        have hdK : (d:ℤ) < K := by
          have : ((d+1:ℕ):ℤ) ≤ K := hd
          push_cast at this
          omega
        have hpos : 0 < K - (d:ℤ) := by omega
        exact mul_pos hpos hgpos
    have hnonneg : ∀ j : ℤ, 0 ≤ j → j ≤ K → j * g ∈ S := by
      intro j hj0 hjK
      have hd : (((K - j).toNat : ℕ) : ℤ) ≤ K := by
        have hcast : ((K - j).toNat : ℤ) = K - j := Int.toNat_of_nonneg (by omega)
        omega
      have h := hdown (K - j).toNat hd
      have hcast : ((K - j).toNat : ℤ) = K - j := Int.toNat_of_nonneg (by omega)
      have heq : (K - ((K - j).toNat : ℤ)) * g = j * g := by
        rw [hcast]; ring
      rwa [heq] at h
    have hconv : ∀ j : ℤ, |j| ≤ K → j * g ∈ S := by
      intro j hj
      have hjK : j ≤ K := (abs_le.mp hj).2
      by_cases hj0 : 0 ≤ j
      · exact hnonneg j hj0 hjK
      · have hjneg : j < 0 := by omega
        have hle : -j ≤ K := by
          have := (abs_le.mp hj).1
          omega
        have hmem := hnonneg (-j) (by omega) hle
        have hsym' : -((-j) * g) ∈ S := hsym _ hmem
        have heq : j * g = -((-j) * g) := by ring
        rwa [heq]
    refine ⟨g, K, ?_⟩
    intro x
    constructor
    · intro hxS
      rcases lt_trichotomy x 0 with hxneg | hx0 | hxpos
      · have hmem : -x ∈ S := hsym x hxS
        have hpos : 0 < -x := by omega
        obtain ⟨k, hk0, hkx⟩ := hdiv (-x) hmem hpos
        have hkK : k ≤ K := by
          have hle : k * g ≤ K * g := by
            rw [← hkx, ← hMK]
            exact hMge (-x) hmem
          exact le_of_mul_le_mul_right hle hgpos
        have hxg : x = -(k * g) := by rw [← hkx]; ring
        exact ⟨-k, by rw [abs_neg, abs_of_nonneg hk0]; exact hkK, by rw [hxg]; ring⟩
      · exact ⟨0, by simpa using hK0, by rw [hx0]; ring⟩
      · obtain ⟨k, hk0, hkx⟩ := hdiv x hxS hxpos
        have hkK : k ≤ K := by
          have hle : k * g ≤ K * g := by
            rw [← hkx, ← hMK]
            exact hMge x hxS
          exact le_of_mul_le_mul_right hle hgpos
        exact ⟨k, by rw [abs_of_nonneg hk0]; exact hkK, hkx⟩
    · rintro ⟨k, hk, rfl⟩
      exact hconv k hk
