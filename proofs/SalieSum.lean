import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The prime-modulus Salié sum evaluation for the sums arising in the
weight-3/2 Fourier coefficient estimate. The statements use an arbitrary
primitive additive character of an odd finite field. -/

namespace Erdos1107Research

open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def quadraticComplex (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

private theorem quadraticComplex_isQuadratic : (quadraticComplex F).IsQuadratic :=
  MulChar.IsQuadratic.comp (quadraticChar_isQuadratic F) (Int.castRingHom ℂ)

private lemma quadraticComplex_sq (x : F) (hx : x ≠ 0) : quadraticComplex F x ^ 2 = 1 := by
  change ((quadraticChar F x : ℤ) : ℂ) ^ 2 = 1
  exact_mod_cast quadraticChar_sq_one hx

private theorem sum_squares_character (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hF : ringChar F ≠ 2) :
    ∑ x : F, ψ (x ^ 2) = gaussSum (quadraticComplex F) ψ := by
  classical
  calc
    ∑ x : F, ψ (x ^ 2) = ∑ y : F, ∑ x ∈ Finset.univ.filter (fun x : F => x ^ 2 = y), ψ y := by
      exact (Finset.sum_fiberwise' Finset.univ (fun x : F => x ^ 2) ψ).symm
    _ = ∑ y : F, (quadraticComplex F y + 1) * ψ y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      change (↑((Finset.univ.filter fun x : F => x ^ 2 = y).card) : ℂ) =
        ((quadraticChar F y : ℤ) : ℂ) + 1
      have hcount := quadraticChar_card_sqrts hF y
      rw [Set.toFinset_ofPred] at hcount
      exact_mod_cast hcount
    _ = _ := by
      have hsum := AddChar.sum_mulShift (1 : F) hψ
      simp at hsum
      simp only [add_mul, one_mul, Finset.sum_add_distrib, gaussSum, hsum, add_zero]

private theorem sum_scaled_squares (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, ψ (c * x ^ 2) = quadraticComplex F c * gaussSum (quadraticComplex F) ψ := by
  have hshift : (ψ.mulShift c).IsPrimitive := by
    intro t ht
    rw [AddChar.mulShift_mulShift]
    exact hψ (mul_ne_zero hc ht)
  calc
    ∑ x : F, ψ (c * x ^ 2) = gaussSum (quadraticComplex F) (ψ.mulShift c) :=
      sum_squares_character (ψ.mulShift c) hshift hF
    _ = _ := by
      simpa only [Units.val_mk0, quadraticComplex_isQuadratic.inv] using
        gaussSum_mulShift_eq (quadraticComplex F) ψ (Units.mk0 c hc)

/-- Scaling the homogeneous Gauss sum at an odd finite field multiplies it by
the value of the quadratic character at the scaling parameter. -/
theorem sum_squares_mul_quadraticChar (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    (∑ x : F, ψ (c * x ^ 2)) = (quadraticChar F c : ℂ) * ∑ x : F, ψ (x ^ 2) := by
  rw [sum_squares_character ψ hψ hF]
  exact sum_scaled_squares ψ hψ hF hc

private theorem sum_completed_square (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, ψ (c * x ^ 2 + x) =
      ψ (-(4 * c)⁻¹) * (quadraticComplex F c * gaussSum (quadraticComplex F) ψ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by simpa only [show (4 : F) = 2 * 2 by ring] using mul_ne_zero h2 h2
  have hc' (x : F) : c * x ^ 2 + x = -(4 * c)⁻¹ + c * (x + (2 * c)⁻¹) ^ 2 := by
    field_simp
    ring
  simp_rw [hc', AddChar.map_add_eq_mul, ← Finset.mul_sum]
  have htranslate := Equiv.sum_comp (Equiv.addRight (2 * c)⁻¹) (fun x => ψ (c * x ^ 2))
  change (∑ x : F, ψ (c * (x + (2 * c)⁻¹) ^ 2)) = ∑ x : F, ψ (c * x ^ 2) at htranslate
  rw [htranslate]
  rw [sum_scaled_squares ψ hψ hF hc]

/-- Salié's evaluation, with the zero term harmless since the quadratic
character vanishes there. Specializing to `ZMod p` gives the prime-modulus sum. -/
theorem salie_sum_evaluation (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (hF : ringChar F ≠ 2) (a b : F) (hb : b ≠ 0) :
    (∑ x : F, quadraticComplex F x * ψ (a * x + b / x)) =
      gaussSum (quadraticComplex F) ψ * quadraticComplex F b *
        ∑ y : F, if y ^ 2 = 4 * a * b then ψ y else 0 := by
  let χ := quadraticComplex F
  let G := gaussSum χ ψ
  let S := ∑ x : F, χ x * ψ (a * x + b / x)
  let R := ∑ y : F, if y ^ 2 = 4 * a * b then ψ y else 0
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hχ : χ.IsQuadratic := quadraticComplex_isQuadratic
  have hn : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hroot : (Fintype.card F : ℂ) * R =
      ∑ t : F, ψ (-(4 * a * b * t)) * (∑ y : F, ψ (t * y ^ 2 + y)) := by
    calc
      (Fintype.card F : ℂ) * R =
          ∑ y : F, (∑ t : F, ψ (t * (y ^ 2 - 4 * a * b))) * ψ y := by
        change (Fintype.card F : ℂ) * (∑ y : F, if y ^ 2 = 4 * a * b then ψ y else 0) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.sum_mulShift _ hψ]
        simp only [sub_eq_zero]
        split_ifs <;> simp
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← AddChar.map_add_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        ring
  have hsum : (Fintype.card F : ℂ) * R = χ (-b) * G * S := by
    rw [hroot]
    let e : F ≃ F := Equiv.mulLeft₀ (-(4 * b)) (neg_ne_zero.mpr (mul_ne_zero h4 hb))
    have hchange : S = ∑ t : F, χ (-(4 * b) * t) * ψ (a * (-(4 * b) * t) + b / (-(4 * b) * t)) :=
      (Equiv.sum_comp e (fun x => χ x * ψ (a * x + b / x))).symm
    rw [hchange, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = 0
    · have hz := AddChar.sum_mulShift (1 : F) hψ
      simp at hz
      simp [ht, hz, MulChar.map_zero]
    · rw [sum_completed_square ψ hψ hF ht]
      have hphase : -(4 * a * b * t) - (4 * t)⁻¹ = a * (-(4 * b) * t) + b / (-(4 * b) * t) := by
        field_simp
        ring
      have hscale : χ (-(4 * b) * t) = χ (-b) * χ t := by
        rw [show -(4 * b) * t = ((2 : F) ^ 2) * (-b) * t by ring, map_mul, map_mul]
        change (((quadraticChar F ((2 : F) ^ 2) : ℤ) : ℂ) * χ (-b)) * χ t = χ (-b) * χ t
        rw [quadraticChar_sq_one' h2, Int.cast_one, one_mul]
      rw [hscale, ← hphase, sub_eq_add_neg, AddChar.map_add_eq_mul]
      have hc := quadraticComplex_sq (-b) (neg_ne_zero.mpr hb)
      change χ (-b) ^ 2 = 1 at hc
      change ψ (-(4 * a * b * t)) * (ψ (-(4 * t)⁻¹) * (χ t * G)) =
        χ (-b) * G * (χ (-b) * χ t * (ψ (-(4 * a * b * t)) * ψ (-(4 * t)⁻¹)))
      linear_combination -(ψ (-(4 * a * b * t)) * ψ (-(4 * t)⁻¹) * χ t * G) * hc
  have hχ₁ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hG : G ^ 2 = χ (-1) * (Fintype.card F : ℂ) := gaussSum_sq hχ₁ hχ hψ
  have hbχ := quadraticComplex_sq b hb
  have hneg : χ (-b) = χ (-1) * χ b := by rw [← map_mul]; congr 1; ring
  have hsq := quadraticComplex_sq (-1 : F) (neg_ne_zero.mpr one_ne_zero)
  change χ b ^ 2 = 1 at hbχ
  change χ (-1) ^ 2 = 1 at hsq
  change S = G * χ b * R
  apply mul_left_cancel₀ hn
  symm
  calc
    _ = (G * χ b) * ((Fintype.card F : ℂ) * R) := by ring
    _ = (G * χ b) * (χ (-b) * G * S) := by rw [hsum]
    _ = G ^ 2 * χ (-1) * χ b ^ 2 * S := by rw [hneg]; ring
    _ = χ (-1) ^ 2 * (Fintype.card F : ℂ) * S := by rw [hG, hbχ]; ring
    _ = (Fintype.card F : ℂ) * S := by rw [hsq, one_mul]

#print axioms salie_sum_evaluation

end Erdos1107Research
