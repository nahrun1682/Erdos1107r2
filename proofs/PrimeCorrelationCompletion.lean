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

#print axioms incomplete_inverse_correlation_le_log

end Erdos1107Research
