import BilinearInversePhase
import InverseSumCompletion

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- The inverse frequency in a correlation of two dilations. -/
def inverseCorrelationFrequency {q : ℕ} (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ) : ZMod q :=
  c * ((p₂ : ZMod q) - (p₁ : ZMod q)) * (↑(p₁ * p₂)⁻¹ : ZMod q)

/-- The correlation is a single inverse phase, including the vanishing
at nonunits. -/
theorem inversePhase_dilation_correlation {q : ℕ} [NeZero q] (c x : ZMod q)
    (p₁ p₂ : (ZMod q)ˣ) :
    inversePhase c (x * (p₁ : ZMod q)) * conj (inversePhase c (x * (p₂ : ZMod q))) =
      inversePhase (inverseCorrelationFrequency c p₁ p₂) x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [← Units.val_mul, ← Units.val_mul, inversePhase_unit, inversePhase_unit, inversePhase_unit]
    exact stdAddChar_inverse_correlation c u p₁ p₂
  · have hx₁ : ¬ IsUnit (x * (p₁ : ZMod q)) := fun h => hx (isUnit_of_mul_isUnit_left h)
    have hx₂ : ¬ IsUnit (x * (p₂ : ZMod q)) := fun h => hx (isUnit_of_mul_isUnit_left h)
    simp only [inversePhase, dif_neg hx, dif_neg hx₁, dif_neg hx₂, zero_mul]

/-- Pass from a uniform complete-sum estimate to the incomplete correlation
over a finite interval, with its complete mean isolated. -/
theorem incomplete_inverse_correlation_le_log {q : ℕ} [NeZero q]
    (X : ℕ) (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k : ZMod q, k ≠ 0 →
      ‖completeKloosterman (inverseCorrelationFrequency c p₁ p₂) (-k)‖ ≤ B) :
    ‖(∑ x ∈ Finset.range X,
        inversePhase c ((x : ZMod q) * (p₁ : ZMod q)) *
          conj (inversePhase c ((x : ZMod q) * (p₂ : ZMod q)))) -
      (X : ℂ) / q * completeKloosterman (inverseCorrelationFrequency c p₁ p₂) 0‖
        ≤ B * (1 + Real.log q) := by
  simp only [inversePhase_dilation_correlation]
  exact incompleteInverse_le_log X _ B hB hK

/-- Completion on a subinterval, obtained from the two prefix sums with
their complete means removed. -/
theorem incompleteInverse_Ico_le_log {q : ℕ} [NeZero q]
    (L U : ℕ) (hLU : L ≤ U) (c : ZMod q) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k : ZMod q, k ≠ 0 → ‖completeKloosterman c (-k)‖ ≤ B) :
    ‖(∑ x ∈ Finset.Ico L U, inversePhase c (x : ZMod q)) -
      ((U - L : ℕ) : ℂ) / q * completeKloosterman c 0‖ ≤ 2 * (B * (1 + Real.log q)) := by
  let F (x : ℕ) := inversePhase c (x : ZMod q)
  let M := completeKloosterman c 0
  let R (X : ℕ) := (∑ x ∈ Finset.range X, F x) - (X : ℂ) / q * M
  have hbound (X : ℕ) : ‖R X‖ ≤ B * (1 + Real.log q) :=
    incompleteInverse_le_log X c B hB hK
  change ‖(∑ x ∈ Finset.Ico L U, F x) - ((U - L : ℕ) : ℂ) / q * M‖ ≤ _
  rw [Finset.sum_Ico_eq_sub _ hLU, Nat.cast_sub hLU]
  calc
    _ = ‖R U - R L‖ := by congr 1; unfold R; ring
    _ ≤ ‖R U‖ + ‖R L‖ := norm_sub_le _ _
    _ ≤ B * (1 + Real.log q) + B * (1 + Real.log q) := add_le_add (hbound U) (hbound L)
    _ = _ := by ring

/-- Fourier completion for a dilation correlation on a subinterval. -/
theorem incomplete_inverse_correlation_Ico_le_log {q : ℕ} [NeZero q]
    (L U : ℕ) (hLU : L ≤ U) (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k : ZMod q, k ≠ 0 →
      ‖completeKloosterman (inverseCorrelationFrequency c p₁ p₂) (-k)‖ ≤ B) :
    ‖(∑ x ∈ Finset.Ico L U,
        inversePhase c ((x : ZMod q) * (p₁ : ZMod q)) *
          conj (inversePhase c ((x : ZMod q) * (p₂ : ZMod q)))) -
      ((U - L : ℕ) : ℂ) / q * completeKloosterman (inverseCorrelationFrequency c p₁ p₂) 0‖
        ≤ 2 * (B * (1 + Real.log q)) := by
  simp only [inversePhase_dilation_correlation]
  exact incompleteInverse_Ico_le_log L U hLU _ B hB hK

#print axioms incomplete_inverse_correlation_le_log
#print axioms incomplete_inverse_correlation_Ico_le_log

end Erdos1107Research
