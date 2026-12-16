import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos1107Research

open Filter

def SphereWithCoordinateMultiple (q n : ℕ) : Prop :=
  ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) ∧ (q : ℤ) ∣ z

private theorem nat_representation_of_int (a n : ℕ) (x y z : ℤ)
    (h : x ^ 2 + y ^ 2 + (a : ℤ) * z ^ 2 = (n : ℤ)) :
    ∃ u v w : ℕ, u ^ 2 + v ^ 2 + a * w ^ 2 = n := by
  refine ⟨x.natAbs, y.natAbs, z.natAbs, ?_⟩
  have sq (t : ℤ) : (t.natAbs : ℤ) ^ 2 = t ^ 2 := by
    rw [Int.natCast_natAbs, sq_abs]
  exact_mod_cast (show (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 +
    (a : ℤ) * (z.natAbs : ℤ) ^ 2 = (n : ℤ) by rw [sq, sq, sq]; exact h)

theorem fixed25_of_sphere {n : ℕ} (h : SphereWithCoordinateMultiple 5 n) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 25 * z ^ 2 = n := by
  obtain ⟨x, y, z, hz, w, hw⟩ := h
  apply nat_representation_of_int 25 n x y w
  change x ^ 2 + y ^ 2 + 25 * w ^ 2 = (n : ℤ)
  rw [hw] at hz
  change x ^ 2 + y ^ 2 + (5 * w) ^ 2 = (n : ℤ) at hz
  nlinarith only [hz]

/-- Multiplication by a Gaussian integer of norm 5 identifies the fixed form at
125 with three-square representations of `5 * n` having a coordinate divisible by 25. -/
theorem fixed125_iff_sphere (n : ℕ) :
    (∃ x y z : ℕ, x ^ 2 + y ^ 2 + 125 * z ^ 2 = n) ↔
      SphereWithCoordinateMultiple 25 (5 * n) := by
  constructor
  · rintro ⟨x, y, z, h⟩
    have he : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + 125 * (z : ℤ) ^ 2 = (n : ℤ) := by
      exact_mod_cast h
    refine ⟨(x : ℤ) - 2 * y, 2 * (x : ℤ) + y, 25 * (z : ℤ), ?_, ⟨z, rfl⟩⟩
    push_cast
    nlinarith only [he]
  · rintro ⟨x, y, z, h, w, hw⟩
    rw [hw] at h
    push_cast at h
    have hxy : x ^ 2 + y ^ 2 ≡ 0 [ZMOD 5] := by
      apply Int.modEq_zero_iff_dvd.mpr
      refine ⟨(n : ℤ) - 125 * w ^ 2, ?_⟩
      nlinarith only [h]
    have hxy' : (x % 5) ^ 2 + (y % 5) ^ 2 ≡ 0 [ZMOD 5] :=
      (((Int.mod_modEq x 5).pow 2).add ((Int.mod_modEq y 5).pow 2)).trans hxy
    have relation : ∀ a b : Fin 5,
        (((a : ℕ) : ℤ) ^ 2 + ((b : ℕ) : ℤ) ^ 2) % 5 = 0 →
        (((a : ℕ) : ℤ) + 2 * ((b : ℕ) : ℤ)) % 5 = 0 ∨
          (2 * ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ)) % 5 = 0 := by decide
    have hxlo : 0 ≤ x % 5 := Int.emod_nonneg _ (by decide)
    have hylo : 0 ≤ y % 5 := Int.emod_nonneg _ (by decide)
    have hxhi : x % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    have hyhi : y % 5 < 5 := Int.emod_lt_of_pos _ (by decide)
    let a : Fin 5 := ⟨(x % 5).toNat, by omega⟩
    let b : Fin 5 := ⟨(y % 5).toNat, by omega⟩
    have ha : ((a : ℕ) : ℤ) = x % 5 := Int.toNat_of_nonneg hxlo
    have hb : ((b : ℕ) : ℤ) = y % 5 := Int.toNat_of_nonneg hylo
    have hres : (((a : ℕ) : ℤ) ^ 2 + ((b : ℕ) : ℤ) ^ 2) % 5 = 0 := by
      rw [ha, hb]
      exact hxy'
    obtain ⟨X, hX, hsign⟩ : ∃ X : ℤ, X ^ 2 = x ^ 2 ∧ 5 ∣ X + 2 * y := by
      rcases relation a b hres with r | r
      · refine ⟨x, rfl, ?_⟩
        rw [ha, hb] at r
        omega
      · refine ⟨-x, by ring, ?_⟩
        rw [ha, hb] at r
        omega
    obtain ⟨u, hu⟩ := hsign
    obtain ⟨v, hv⟩ : 5 ∣ y - 2 * X := by
      refine ⟨y - 2 * u, ?_⟩
      omega
    have hnorm : (X + 2 * y) ^ 2 + (y - 2 * X) ^ 2 = 5 * (x ^ 2 + y ^ 2) := by
      calc
        _ = 5 * (X ^ 2 + y ^ 2) := by ring
        _ = _ := by rw [hX]
    rw [hu, hv] at hnorm
    apply nat_representation_of_int 125 n u v w
    change u ^ 2 + v ^ 2 + 125 * w ^ 2 = (n : ℤ)
    nlinarith only [h, hnorm]

/-- A single fixed-coordinate congruence on the ordinary three-square sphere
supplies both large coprime sectors of the fixed-form reduction. -/
theorem fixed_sectors_of_spheres
    (hs : ∀ᶠ m : ℕ in atTop, m % 8 = 3 → ¬ 25 ∣ m → SphereWithCoordinateMultiple 25 m) :
    (∀ᶠ n : ℕ in atTop, n % 8 = 7 → ¬ 5 ∣ n →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 125 * z ^ 2 = n) ∧
    (∀ᶠ n : ℕ in atTop, n % 8 = 3 → ¬ 5 ∣ n →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 25 * z ^ 2 = n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  refine ⟨eventually_atTop.mpr ⟨N, ?_⟩, eventually_atTop.mpr ⟨N, ?_⟩⟩
  · intro n hn hn8 hn5
    have hn25 : ¬ 25 ∣ 5 * n := by omega
    exact (fixed125_iff_sphere n).mpr (hN (5 * n) (by omega) (by omega) hn25)
  · intro n hn hn8 hn5
    have hn25 : ¬ 25 ∣ n := by omega
    obtain ⟨x, y, z, h, hz⟩ := hN n hn hn8 hn25
    exact fixed25_of_sphere ⟨x, y, z, h, (by decide : (5 : ℤ) ∣ 25).trans hz⟩

#print axioms fixed125_iff_sphere
#print axioms fixed_sectors_of_spheres

end Erdos1107Research
