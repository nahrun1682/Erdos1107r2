import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace Erdos1107Research

/-- A sufficient set of scale inequalities for power saving in the middle
range. The divisor counts, reciprocal weights, and logarithm are collected
in the product D * W * logWeight. -/
theorem middleRange_correlation_power_le {n X q G D W logWeight Cq Cg Cm Cw : ℝ}
    (hn : 1 ≤ n) (hqpos : 0 < q) (hG : 0 ≤ G) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hlog : 1 ≤ logWeight)
    (hCq : 0 ≤ Cq) (hCg : 0 ≤ Cg) (_hCm : 0 ≤ Cm) (hCw : 0 ≤ Cw)
    (hX : n ^ ((2 : ℝ) / 5) ≤ X)
    (hq : q ≤ Cq * X * n ^ ((3 : ℝ) / 100))
    (hg : G ≤ Cg * n ^ ((1 : ℝ) / 50))
    (hmean : G / q ≤ Cm * n ^ (-(1 : ℝ) / 25))
    (hweights : D * W * logWeight ≤ Cw * n ^ ((1 : ℝ) / 50)) :
    D * W * (4 * q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) * logWeight + X * (G / q)) ≤
      (4 * (Cq ^ ((3 : ℝ) / 4) * Cg ^ ((1 : ℝ) / 4)) + Cm) *
        Cw * X * n ^ (-(1 : ℝ) / 50) := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hXpos : 0 < X := (Real.rpow_pos_of_pos hnpos _).trans_le hX
  have hq' : q ^ ((3 : ℝ) / 4) ≤ Cq ^ ((3 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) * n ^ ((9 : ℝ) / 400) := by
    refine (Real.rpow_le_rpow hqpos.le hq (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hCq hXpos.le, ← Real.rpow_mul hnpos.le]
    norm_num
  have hg' : G ^ ((1 : ℝ) / 4) ≤ Cg ^ ((1 : ℝ) / 4) * n ^ ((1 : ℝ) / 200) := by
    refine (Real.rpow_le_rpow hG hg (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow hCg (by positivity), ← Real.rpow_mul hnpos.le]
    norm_num
  have hxinv : X ^ (-(1 : ℝ) / 4) ≤ n ^ (-(1 : ℝ) / 10) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnpos _) hX (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hnpos.le]
    norm_num
  have hxpow : X ^ ((3 : ℝ) / 4) * X⁻¹ = X ^ (-(1 : ℝ) / 4) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hXpos]
    norm_num
  let H := Cq ^ ((3 : ℝ) / 4) * Cg ^ ((1 : ℝ) / 4)
  have hosc : q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) / X ≤ H * n ^ (-(1 : ℝ) / 25) := by
    calc
      _ ≤ (Cq ^ ((3 : ℝ) / 4) * X ^ ((3 : ℝ) / 4) * n ^ ((9 : ℝ) / 400)) *
          (Cg ^ ((1 : ℝ) / 4) * n ^ ((1 : ℝ) / 200)) / X :=
        div_le_div_of_nonneg_right (mul_le_mul hq' hg' (by positivity) (by positivity)) hXpos.le
      _ = H * (n ^ ((9 : ℝ) / 400) * n ^ ((1 : ℝ) / 200)) * (X ^ ((3 : ℝ) / 4) * X⁻¹) := by
        unfold H
        ring
      _ ≤ H * (n ^ ((9 : ℝ) / 400) * n ^ ((1 : ℝ) / 200)) * n ^ (-(1 : ℝ) / 10) := by
        rw [hxpow]
        exact mul_le_mul_of_nonneg_left hxinv (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
        apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
        unfold H
        positivity
  have hrel : 4 * (q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) / X) + G / q ≤
      (4 * H + Cm) * n ^ (-(1 : ℝ) / 25) := by
    have hcon := add_le_add (mul_le_mul_of_nonneg_left hosc (by norm_num : (0 : ℝ) ≤ 4)) hmean
    exact hcon.trans_eq (by ring)
  have hrel₀ : 0 ≤ 4 * (q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) / X) + G / q := by positivity
  calc
    _ ≤ D * W * (4 * q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) * logWeight + (X * (G / q)) * logWeight) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (le_refl _) (le_mul_of_one_le_right (by positivity) hlog)
    _ = (D * W * logWeight) *
        (X * (4 * (q ^ ((3 : ℝ) / 4) * G ^ ((1 : ℝ) / 4) / X) + G / q)) := by
      field_simp
    _ ≤ (Cw * n ^ ((1 : ℝ) / 50)) *
        (X * ((4 * H + Cm) * n ^ (-(1 : ℝ) / 25))) := by
      exact mul_le_mul hweights (mul_le_mul_of_nonneg_left hrel hXpos.le) (by positivity) (by positivity)
    _ = (4 * H + Cm) * Cw * X * (n ^ ((1 : ℝ) / 50) * n ^ (-(1 : ℝ) / 25)) := by ring
    _ = _ := by rw [← Real.rpow_add hnpos]; unfold H; norm_num

#print axioms middleRange_correlation_power_le

end Erdos1107Research
