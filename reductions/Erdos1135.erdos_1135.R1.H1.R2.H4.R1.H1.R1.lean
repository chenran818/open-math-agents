import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1

-- Reduction Erdos1135.erdos_1135.R1.H1.R2.H4.R1.H1.R1 of step Erdos1135.erdos_1135.R1.H1.R2.H4.R1.H1
-- Credit: @chenran818

namespace OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H1_R1


open CollatzConjecture Function

/-- A residue test valid at every level. Agreement of the first j parities
gives an affine iterate on the class, so a descending intercept and a slope
at most one suffice for every lift, not merely for the two samples. -/
private theorem certificate_descent (m n j : ℕ) (hj : j ≤ m)
    (hdrop : (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[j]
      (n % (2^m)) < n % (2^m))
    (hslope : (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[j]
      (2^m + n % (2^m)) ≤ 2^m +
      (fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[j] (n % (2^m))) :
    ∃ k, collatzStep^[k] n < n := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let b := n % (2^m)
  let q := n / (2^m)
  change T^[j] b < b at hdrop
  change T^[j] (2^m + b) ≤ 2^m + T^[j] b at hslope
  have hnq : n = 2^m * q + b := by
    dsimp [q,b]
    exact (Nat.div_add_mod n (2^m)).symm
  let d := 2 ^ (m-j)
  have hd : 2 ^ j * d = 2^m := by
    dsimp [d]
    rw [← pow_add, show j+(m-j)=m by omega]
  obtain ⟨a,ha⟩ := OMA.R_Erdos1135_erdos_1135_R1.residue_affine T (fun _ => rfl) j b
  have ha' := ha d
  rw [hd] at ha'
  have had : a*d ≤ 2^m := by omega
  have hcalc : T^[j] n = a*d*q + T^[j] b := by
    calc
      T^[j] n = T^[j] (2^j * (d*q) + b) := by rw [← Nat.mul_assoc, hd, ← hnq]
      _ = _ := by rw [ha,Nat.mul_assoc]
  obtain ⟨k,hk⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T (fun _ => rfl) n j
  exact ⟨k,by rw [hk,hcalc]; have := Nat.mul_le_mul_right q had; omega⟩


-- Finite residual inputs; prior residue classes are retained.
def H1 : Prop :=
  ∀ n : Fin 32769, 1 < n.val → n.val % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n.val % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
    n.val % 32768 ∉ ([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ) →
    ∃ j : Fin 106, (fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2)^[j.val] n.val < n.val

-- Unbounded residual inputs, excluding every class admitting a 20-bit affine descent.
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → n % 8192 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ) →
    n % 32768 ∉ ([127, 411, 415, 831, 839, 1095, 1151, 1275, 1775, 1903, 8347, 8431, 8795, 9051, 9087, 9371, 9375, 9679, 9711, 9959, 10055, 10075, 16743, 16863, 16871, 17147, 17727, 17735, 17767, 18011, 24639, 24647, 24679, 25247, 25503, 25583, 25691, 25703, 25831, 26087, 26267, 26527, 26535] : List ℕ) → 32768 < n →
    (let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
     let b := n % (2^20)
     ∀ j : Fin 21, ¬ (T^[j.val] b < b ∧ T^[j.val] (2^20 + b) ≤ 2^20 + T^[j.val] b)) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1.H1 := by
  intro h1 h2 n hn h27 h8192 h32768
  by_cases hsmall : n ≤ 32768
  · obtain ⟨j,hj⟩ := h1 ⟨n,by omega⟩ hn h27 h8192 h32768
    obtain ⟨k,hk⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate
      (fun v : ℕ => if v % 2 = 0 then v / 2 else (3*v+1)/2) (fun _ => rfl) n j.val
    exact ⟨k, by rw [hk]; exact hj⟩
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let b := n % (2^20)
  by_cases hcert : ∃ j : Fin 21, T^[j.val] b < b ∧ T^[j.val] (2^20+b) ≤ 2^20+T^[j.val] b
  · obtain ⟨j,hdrop,hslope⟩ := hcert
    exact certificate_descent 20 n j.val (by omega) hdrop hslope
  · apply h2 n hn h27 h8192 h32768 (by omega)
    change ∀ j : Fin 21, ¬ (T^[j.val] b < b ∧ T^[j.val] (2^20+b) ≤ 2^20+T^[j.val] b)
    intro j hj
    exact hcert ⟨j,hj⟩

end OMA.R_Erdos1135_erdos_1135_R1_H1_R2_H4_R1_H1_R1
