import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- The product of two reciprocal weights in a correlation. -/
theorem exp_inverse_mul_conj (κ₁ κ₂ a : ℝ) :
    Complex.exp (Complex.I * ((κ₁ / a : ℝ) : ℂ)) *
      conj (Complex.exp (Complex.I * ((κ₂ / a : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (((κ₁ - κ₂) / a : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  rw [sub_div, Complex.ofReal_sub]
  ring

private theorem partial_summation_range (f g : ℕ → ℂ) (N : ℕ) :
    (∑ x ∈ Finset.range N, f x * g x) =
      (∑ x ∈ Finset.range N, f x) * g N +
        ∑ x ∈ Finset.range N, (∑ i ∈ Finset.range (x + 1), f i) * (g x - g (x + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := f), Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (f := f)]
    ring

private theorem norm_exp_I_mul_sub_le (s t : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |s - t| := by
  calc
    _ = ‖(Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) * Complex.exp (Complex.I * (t : ℂ))‖ := by
      congr 1
      rw [sub_mul, ← Complex.exp_add, one_mul]
      congr 2
      push_cast
      ring
    _ = ‖Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1‖ := by
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t)

/-- Partial summation for the smooth phase left after reciprocity. The loss
depends on the phase argument at the lower endpoint of the interval. -/
theorem norm_sum_mul_exp_inverse_le (f : ℕ → ℂ) (N : ℕ) {L : ℝ} (hL : 0 < L)
    (k B : ℝ) (hB : 0 ≤ B)
    (hF : ∀ n ≤ N, ‖∑ x ∈ Finset.range n, f x‖ ≤ B) :
    ‖∑ x ∈ Finset.range N, f x * Complex.exp (Complex.I * ((k / (L + x) : ℝ) : ℂ))‖
        ≤ B * (1 + |k| / L) := by
  let g (x : ℕ) := Complex.exp (Complex.I * ((k / (L + x) : ℝ) : ℂ))
  let d (x : ℕ) : ℝ := 1 / (L + x)
  have hdiff (x : ℕ) : ‖g x - g (x + 1)‖ ≤ |k| * (d x - d (x + 1)) := by
    refine (norm_exp_I_mul_sub_le _ _).trans_eq ?_
    have hmono : d (x + 1) ≤ d x := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    change |k / (L + x) - k / (L + ((x + 1 : ℕ) : ℝ))| = _
    rw [show k / (L + x) - k / (L + ((x + 1 : ℕ) : ℝ)) = k * (d x - d (x + 1)) by
      simp only [d, div_eq_mul_inv, one_mul, mul_sub], abs_mul, abs_of_nonneg (sub_nonneg.mpr hmono)]
  have htel (X : ℕ) : (∑ x ∈ Finset.range X, (d x - d (x + 1))) = d 0 - d X := by
    induction X with
    | zero => simp
    | succ X ih => rw [Finset.sum_range_succ, ih]; ring
  change ‖∑ x ∈ Finset.range N, f x * g x‖ ≤ _
  rw [partial_summation_range f g N]
  calc
    _ ≤ B + ∑ x ∈ Finset.range N, B * (|k| * (d x - d (x + 1))) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, show ‖g N‖ = 1 from Complex.norm_exp_I_mul_ofReal _ , mul_one]
        exact hF N le_rfl
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
        rw [norm_mul]
        exact mul_le_mul (hF (x + 1) (Finset.mem_range.mp hx)) (hdiff x) (norm_nonneg _) hB
    _ = B + B * |k| * (d 0 - d N) := by
      simp only [← Finset.mul_sum, htel, mul_assoc]
    _ ≤ B + B * |k| * d 0 := by
      gcongr
      exact sub_le_self _ (by dsimp [d]; positivity)
    _ = _ := by simp only [d, Nat.cast_zero, add_zero, div_eq_mul_inv, one_mul]; ring

#print axioms norm_sum_mul_exp_inverse_le

end Erdos1107Research
