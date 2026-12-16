import KloostermanCompletionBound
import RamanujanMean
import SmoothInverseWeight

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- An incomplete inverse phase on a subinterval, including its zero
frequency. The bound takes any upper bound on the common divisor. -/
theorem norm_inversePhase_Ico_le {q L U G : ℕ} [NeZero q]
    (hLU : L ≤ U) (d : ZMod q) (hG : d.val.gcd q ≤ G) :
    ‖(∑ x ∈ Finset.Ico L U, inversePhase d (x : ZMod q))‖ ≤
      4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + ((U - L : ℕ) : ℝ) / q * ((q.divisors.card : ℝ) * G) := by
  let B := 2 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4)
  let S := ∑ x ∈ Finset.Ico L U, inversePhase d (x : ZMod q)
  let M := ((U - L : ℕ) : ℂ) / q * completeKloosterman d 0
  have hGreal : (d.val.gcd q : ℝ) ≤ G := by exact_mod_cast hG
  have hK (k : ZMod q) : ‖completeKloosterman d k‖ ≤ B := by
    refine (norm_completeKloosterman_le_three_fourths d k).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hGreal (by norm_num))
      (by positivity)
  have hrem : ‖S - M‖ ≤ 2 * (B * (1 + Real.log q)) :=
    incompleteInverse_Ico_le_log L U hLU d B (by dsimp [B]; positivity)
      (fun k _ => hK (-k))
  have hmean : ‖M‖ ≤ ((U - L : ℕ) : ℝ) / q * ((q.divisors.card : ℝ) * G) := by
    simp only [M, norm_mul, norm_div, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_completeKloosterman_zero_le d).trans
      (mul_le_mul_of_nonneg_left hGreal (by positivity))) (by positivity)
  change ‖S‖ ≤ _
  calc
    _ = ‖(S - M) + M‖ := by rw [sub_add_cancel]
    _ ≤ ‖S - M‖ + ‖M‖ := norm_add_le _ _
    _ ≤ 2 * (B * (1 + Real.log q)) + ((U - L : ℕ) : ℝ) / q * ((q.divisors.card : ℝ) * G) :=
      add_le_add hrem hmean
    _ = _ := by unfold B; ring

/-- An incomplete dilation correlation on a subinterval, including its zero frequency. -/
theorem norm_inverse_correlation_Ico_le {q L U G : ℕ} [NeZero q]
    (hLU : L ≤ U) (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ)
    (hG : (inverseCorrelationFrequency c p₁ p₂).val.gcd q ≤ G) :
    ‖(∑ x ∈ Finset.Ico L U,
        inversePhase c ((x : ZMod q) * (p₁ : ZMod q)) *
          conj (inversePhase c ((x : ZMod q) * (p₂ : ZMod q))))‖ ≤
      4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + ((U - L : ℕ) : ℝ) / q * ((q.divisors.card : ℝ) * G) := by
  simp only [inversePhase_dilation_correlation]
  exact norm_inversePhase_Ico_le hLU _ hG

/-- The interval bound remains valid with the reciprocal weight from the
phase reciprocity formula, with the partial summation loss made explicit. -/
theorem norm_weighted_inversePhase_le {q L N G : ℕ} [NeZero q]
    (hL : 0 < L) (d : ZMod q) (k : ℝ) (hG : d.val.gcd q ≤ G) :
    ‖∑ x ∈ Finset.range N,
        inversePhase d ((L + x : ℕ) : ZMod q) *
        Complex.exp (Complex.I * ((k / ((L : ℝ) + x) : ℝ) : ℂ))‖ ≤
      (4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + (N : ℝ) / q * ((q.divisors.card : ℝ) * G)) * (1 + |k| / L) := by
  let B := 4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
    (1 + Real.log q) + (N : ℝ) / q * ((q.divisors.card : ℝ) * G)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hpow : 0 ≤ B := by dsimp [B]; positivity
  refine norm_sum_mul_exp_inverse_le _ N (by exact_mod_cast hL) k B hpow (fun X hX => ?_)
  have hle : L ≤ L + X := Nat.le_add_right _ _
  have hbound := norm_inversePhase_Ico_le hle d hG
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hbound
  refine hbound.trans ?_
  dsimp only [B]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hX) (by positivity)) (by positivity))

theorem norm_weighted_inverse_correlation_le {q L N G : ℕ} [NeZero q]
    (hL : 0 < L) (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ) (k : ℝ)
    (hG : (inverseCorrelationFrequency c p₁ p₂).val.gcd q ≤ G) :
    ‖∑ x ∈ Finset.range N,
        (inversePhase c (((L + x : ℕ) : ZMod q) * (p₁ : ZMod q)) *
          conj (inversePhase c (((L + x : ℕ) : ZMod q) * (p₂ : ZMod q)))) *
        Complex.exp (Complex.I * ((k / ((L : ℝ) + x) : ℝ) : ℂ))‖ ≤
      (4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + (N : ℝ) / q * ((q.divisors.card : ℝ) * G)) * (1 + |k| / L) := by
  simp only [inversePhase_dilation_correlation]
  exact norm_weighted_inversePhase_le hL _ k hG

#print axioms norm_inverse_correlation_Ico_le
#print axioms norm_weighted_inverse_correlation_le

end Erdos1107Research
