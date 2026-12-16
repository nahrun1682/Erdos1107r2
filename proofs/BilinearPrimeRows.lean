import BilinearCorrelationBound
import CorrelationFrequencyGCD

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- The periodic inverse phase after dilating the variable, multiplied by
the reciprocal weight left over from reciprocity. -/
noncomputable def bilinearPrimeRow {q : ℕ} [NeZero q]
    (c : ZMod q) (p : (ZMod q)ˣ) (κ : ℝ) (a : ℕ) : ℂ :=
  inversePhase c ((a : ZMod q) * (p : ZMod q)) * Complex.exp (Complex.I * ((κ / a : ℝ) : ℂ))

private theorem bilinearPrimeRow_mul_conj {q : ℕ} [NeZero q] (c : ZMod q)
    (p₁ p₂ : (ZMod q)ˣ) (κ₁ κ₂ : ℝ) (a : ℕ) :
    bilinearPrimeRow c p₁ κ₁ a * conj (bilinearPrimeRow c p₂ κ₂ a) =
      (inversePhase c ((a : ZMod q) * (p₁ : ZMod q)) *
        conj (inversePhase c ((a : ZMod q) * (p₂ : ZMod q)))) *
      Complex.exp (Complex.I * (((κ₁ - κ₂) / a : ℝ) : ℂ)) := by
  have h_exp : Complex.exp (Complex.I * ((κ₁ / a : ℝ) : ℂ)) *
      conj (Complex.exp (Complex.I * ((κ₂ / a : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (((κ₁ - κ₂) / a : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    congr 1
    rw [sub_div, Complex.ofReal_sub]
    ring
  simp only [bilinearPrimeRow, map_mul, ← h_exp]
  ring

/-- The explicit correlation bound for the completion in the variable a.
Here b is the other factor pair variable and r is the residual modulus. -/
theorem norm_bilinearPrimeRow_correlation_le {b r P₁ P₂ n L N : ℕ}
    [NeZero b] [NeZero (b * r)] (hL : 0 < L)
    (hbr : b.Coprime r) (hn : (4 * n).Coprime b) (s : ZMod r)
    (p₁ p₂ : (ZMod (b * r))ˣ)
    (hp₁ : (p₁ : ZMod (b * r)) = (P₁ : ZMod (b * r)))
    (hp₂ : (p₂ : ZMod (b * r)) = (P₂ : ZMod (b * r))) (hP : P₁ < P₂) (κ₁ κ₂ : ℝ) :
    let q := b * r
    let c := (2 * (n : ZMod q)) * bilinearPhaseCoefficient hbr s
    let G := r * (P₂ - P₁)
    ‖∑ a ∈ Finset.Ico L (L + N), bilinearPrimeRow c p₁ κ₁ a * conj (bilinearPrimeRow c p₂ κ₂ a)‖ ≤
      (4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + (N : ℝ) / q * ((q.divisors.card : ℝ) * G)) * (1 + |κ₁ - κ₂| / L) := by
  dsimp only
  simp_rw [bilinearPrimeRow_mul_conj]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hg := bilinearCorrelationFrequency_gcd_le hbr hn s p₁ p₂ hp₁ hp₂ hP
  simpa only [Nat.cast_add] using
    (norm_weighted_inverse_correlation_le hL _ p₁ p₂ (κ₁ - κ₂) hg (N := N))

#print axioms norm_bilinearPrimeRow_correlation_le

end Erdos1107Research
