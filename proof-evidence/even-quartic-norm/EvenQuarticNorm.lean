import Lean

namespace SunSixtyFour

private theorem evenSquareModFour : ∀ u : Fin 4, u.val ^ 2 % 4 = u.val % 2 := by
  decide +kernel

private theorem quarticContributionModFour : ∀ s : Fin 4,
    (7 * s.val ^ 4) % 4 = 0 ∨ (7 * s.val ^ 4) % 4 = 3 := by
  decide +kernel

private theorem squareModFour (u : Nat) : u ^ 2 % 4 = u % 2 := by
  have h := evenSquareModFour ⟨u % 4, by omega⟩
  change (u % 4) ^ 2 % 4 = u % 4 % 2 at h
  rw [← Nat.pow_mod u 2 4, Nat.mod_mod_of_dvd u (by decide : 2 ∣ 4)] at h
  exact h

private theorem quarticModFour (s : Nat) : (7 * s ^ 4) % 4 = 0 ∨ (7 * s ^ 4) % 4 = 3 := by
  have r : (7 * s ^ 4) % 4 = (7 * (s % 4) ^ 4) % 4 := by
    rw [Nat.mul_mod 7 (s ^ 4) 4, Nat.mul_mod 7 ((s % 4) ^ 4) 4, ← Nat.pow_mod s 4 4]
  rw [r]
  exact quarticContributionModFour ⟨s % 4, by omega⟩

private theorem atLeastOneEven {b n s u v : Nat}
    (h : 4 * n = 4 * b + 7 * s ^ 4 + u ^ 2 + v ^ 2) : 2 ∣ u ∨ 2 ∣ v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have hu := squareModFour u
  have hv := squareModFour v
  rcases quarticModFour s with hs | hs <;> omega

private theorem zeroSquareModSixteen : ∀ w : Fin 16, w.val ^ 2 % 16 = 0 → w.val % 4 = 0 := by
  decide +kernel

private theorem divideSquare {w : Nat} (h : w ^ 2 % 16 = 0) : 4 ∣ w := by
  have hw : (w % 16) ^ 2 % 16 = 0 := (Nat.pow_mod w 2 16).symm.trans h
  have hd := zeroSquareModSixteen ⟨w % 16, by omega⟩ hw
  change w % 16 % 4 = 0 at hd
  rw [Nat.mod_mod_of_dvd w (by decide : 4 ∣ 16)] at hd
  exact Nat.dvd_iff_mod_eq_zero.mpr hd

/-- For a fixed eighth-power summand b and an even fourth-power coordinate
2s, exact representation is equivalent to an unrestricted sum of two squares. -/
theorem evenQuartic_iff_twoSquares (n b s : Nat) :
    (∃ y w : Nat, 64 * n = 64 * (b + y ^ 2) + 7 * (2 * s) ^ 4 + w ^ 2) ↔
    (∃ u v : Nat, 4 * n = 4 * b + 7 * s ^ 4 + u ^ 2 + v ^ 2) := by
  constructor
  · rintro ⟨y, w, hw⟩
    have he : 64 * n = 64 * (b + y ^ 2) + 112 * s ^ 4 + w ^ 2 := by
      rw [Nat.mul_pow] at hw
      grind
    obtain ⟨v, hv⟩ := divideSquare (w := w) (by omega)
    rw [hv, Nat.mul_pow] at he
    refine ⟨2 * y, v, ?_⟩
    rw [Nat.mul_pow]
    omega
  · rintro ⟨u, v, h⟩
    have lift : ∀ y w : Nat, 4 * n = 4 * b + 7 * s ^ 4 + (2 * y) ^ 2 + w ^ 2 →
        64 * n = 64 * (b + y ^ 2) + 7 * (2 * s) ^ 4 + (4 * w) ^ 2 := by
      intro y w h'
      rw [Nat.mul_pow] at h'
      rw [Nat.mul_pow, Nat.mul_pow]
      omega
    rcases atLeastOneEven h with ⟨y, hy⟩ | ⟨y, hy⟩
    · rw [hy] at h
      exact ⟨y, 4 * v, lift y v h⟩
    · rw [hy] at h
      have h' : 4 * n = 4 * b + 7 * s ^ 4 + (2 * y) ^ 2 + u ^ 2 := by omega
      exact ⟨y, 4 * u, lift y u h'⟩

private theorem smallNormExcluded : ∀ s : Fin 2, ∀ u v : Fin 11,
    112 ≠ 7 * s.val ^ 4 + u.val ^ 2 + v.val ^ 2 := by
  decide +kernel

/-- With fixed eighth-power contribution zero at input 28, the least even
quartic coordinate is four. -/
theorem firstTwoEvenChoicesFailAt28 {s : Nat} (hs : s < 2) :
    ¬ ∃ y w : Nat, 64 * 28 = 64 * (0 + y ^ 2) + 7 * (2 * s) ^ 4 + w ^ 2 := by
  intro h
  obtain ⟨u, v, he⟩ := (evenQuartic_iff_twoSquares 28 0 s).mp h
  have squareBound (r : Nat) (hr : r ^ 2 ≤ 112) : r < 11 := by
    by_cases small : r < 11
    · exact small
    · have big : 11 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  have excluded := smallNormExcluded ⟨s, hs⟩ ⟨u, squareBound u (by omega)⟩
    ⟨v, squareBound v (by omega)⟩
  change 112 ≠ 7 * s ^ 4 + u ^ 2 + v ^ 2 at excluded
  exact excluded (by omega)

theorem evenWitnessAt28 : 64 * 28 = 64 * (0 + 0 ^ 2) + 7 * 4 ^ 4 + 0 ^ 2 := by
  decide +kernel

private theorem normBounds {a n x s u v : Nat} (ha : a = 1 ∨ a = 3) (hn : n ≤ 79)
    (h : 4 * n = 4 * (a * x ^ 8) + 7 * s ^ 4 + u ^ 2 + v ^ 2) :
    x < 2 ∧ s < 3 ∧ u < 18 ∧ v < 18 := by
  have hx : x < 2 := by
    by_cases small : x < 2
    · exact small
    · have big : 2 ^ 8 ≤ x ^ 8 := Nat.pow_le_pow_left (by omega) 8
      rcases ha with rfl | rfl <;> omega
  have hs : s < 3 := by
    by_cases small : s < 3
    · exact small
    · have big : 3 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega
  have squareBound (r : Nat) (hr : r ^ 2 ≤ 316) : r < 18 := by
    by_cases small : r < 18
    · exact small
    · have big : 18 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  exact ⟨hx, hs, squareBound u (by omega), squareBound v (by omega)⟩

private theorem norm43Excluded : ∀ x : Fin 2, ∀ s : Fin 3, ∀ u v : Fin 18,
    4 * 43 ≠ 4 * (1 * x.val ^ 8) + 7 * s.val ^ 4 + u.val ^ 2 + v.val ^ 2 := by
  decide +kernel

private theorem norm79Excluded : ∀ x : Fin 2, ∀ s : Fin 3, ∀ u v : Fin 18,
    4 * 79 ≠ 4 * (3 * x.val ^ 8) + 7 * s.val ^ 4 + u.val ^ 2 + v.val ^ 2 := by
  decide +kernel

/-- The first form has an exact representation at 43, but every such
representation uses an odd quartic coordinate. -/
theorem requiresOddAt43 :
    (∃ x y z w : Nat, 64 * 43 = 64 * (1 * x ^ 8 + y ^ 2) + 7 * z ^ 4 + w ^ 2) ∧
    ¬ ∃ x y s w : Nat, 64 * 43 = 64 * (1 * x ^ 8 + y ^ 2) + 7 * (2 * s) ^ 4 + w ^ 2 := by
  refine ⟨⟨0, 6, 1, 21, by decide +kernel⟩, ?_⟩
  rintro ⟨x, y, s, w, eq⟩
  obtain ⟨u, v, he⟩ := (evenQuartic_iff_twoSquares 43 (1 * x ^ 8) s).mp ⟨y, w, eq⟩
  obtain ⟨hx, hs, hu, hv⟩ := normBounds (by decide : 1 = 1 ∨ 1 = 3) (by decide) he
  exact norm43Excluded ⟨x, hx⟩ ⟨s, hs⟩ ⟨u, hu⟩ ⟨v, hv⟩ he

/-- The second form has an exact representation at 79, but every such
representation uses an odd quartic coordinate. -/
theorem requiresOddAt79 :
    (∃ x y z w : Nat, 64 * 79 = 64 * (3 * x ^ 8 + y ^ 2) + 7 * z ^ 4 + w ^ 2) ∧
    ¬ ∃ x y s w : Nat, 64 * 79 = 64 * (3 * x ^ 8 + y ^ 2) + 7 * (2 * s) ^ 4 + w ^ 2 := by
  refine ⟨⟨0, 0, 3, 67, by decide +kernel⟩, ?_⟩
  rintro ⟨x, y, s, w, eq⟩
  obtain ⟨u, v, he⟩ := (evenQuartic_iff_twoSquares 79 (3 * x ^ 8) s).mp ⟨y, w, eq⟩
  obtain ⟨hx, hs, hu, hv⟩ := normBounds (by decide : 3 = 1 ∨ 3 = 3) (by decide) he
  exact norm79Excluded ⟨x, hx⟩ ⟨s, hs⟩ ⟨u, hu⟩ ⟨v, hv⟩ he

#print axioms evenQuartic_iff_twoSquares
#print axioms firstTwoEvenChoicesFailAt28
#print axioms evenWitnessAt28
#print axioms requiresOddAt43
#print axioms requiresOddAt79

end SunSixtyFour
