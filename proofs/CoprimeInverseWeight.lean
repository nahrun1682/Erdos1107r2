import BilinearCorrelationBound
import CoprimeIntervalSum
import CorrelationFrequencyGCD

namespace Erdos1107Research

open scoped BigOperators

private theorem inversePhase_unit_mul {q : ℕ} [NeZero q] (c x : ZMod q) (u : (ZMod q)ˣ) :
    inversePhase c ((u : ZMod q) * x) = inversePhase (c * (↑u⁻¹ : ZMod q)) x := by
  by_cases hx : IsUnit x
  · obtain ⟨v, rfl⟩ := hx
    rw [← Units.val_mul, inversePhase_unit, inversePhase_unit, mul_inv_rev, Units.val_mul]
    congr 1
    ring
  · have hu : ¬ IsUnit ((u : ZMod q) * x) := fun h => hx (isUnit_of_mul_isUnit_right h)
    simp only [inversePhase, dif_neg hx, dif_neg hu]

private theorem inversePhase_nonunit_mul {q : ℕ} [NeZero q] (c x y : ZMod q) (hx : ¬ IsUnit x) :
    inversePhase c (x * y) = 0 := by
  have h : ¬ IsUnit (x * y) := fun hy => hx (isUnit_of_mul_isUnit_left hy)
  simp only [inversePhase, dif_neg h]

/-- The interval estimate with coprimality to an additional modulus.
The complete-sum gcd bound survives the dilations in Möbius inversion. -/
theorem norm_coprime_weighted_inversePhase_le {q T L U G : ℕ}
    [NeZero q] [NeZero T] (hL : 0 < L) (hLU : L ≤ U)
    (c : ZMod q) (κ : ℝ) (hG : c.val.gcd q ≤ G) :
    ‖∑ x ∈ Finset.Ico L U, if x.Coprime T then
        inversePhase c (x : ZMod q) * Complex.exp (Complex.I * ((κ / x : ℝ) : ℂ)) else 0‖ ≤
      (T.divisors.card : ℝ) *
        ((4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
          (1 + Real.log q) + ((U - L : ℕ) : ℝ) / q * ((q.divisors.card : ℝ) * G)) * (1 + |κ| / L)) := by
  let H := 4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
    (1 + Real.log q)
  let M := (q.divisors.card : ℝ) * G
  let B := (H + ((U - L : ℕ) : ℝ) / q * M) * (1 + |κ| / L)
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  change _ ≤ (T.divisors.card : ℝ) * B
  apply norm_sum_coprime_interval_le L U _ B
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (NeZero.pos T)
  by_cases hunit : IsUnit (d : ZMod q)
  · let u := hunit.unit
    let L' := L ⌈/⌉ d
    let U' := U ⌈/⌉ d
    let c' := c * (↑u⁻¹ : ZMod q)
    have hL' : 0 < L' := by
      by_contra! h
      have h0 : L' = 0 := Nat.eq_zero_of_le_zero h
      have hl : L ≤ d * L' := (ceilDiv_le_iff_le_mul hdpos).mp le_rfl
      rw [h0, mul_zero] at hl
      exact (not_le_of_gt hL) hl
    have hscale : L ≤ d * L' := (ceilDiv_le_iff_le_mul hdpos).mp le_rfl
    have hN : U' - L' ≤ U - L := by
      have hle : U' ≤ L' + (U - L) := by
        apply (ceilDiv_le_iff_le_mul hdpos).mpr
        rw [mul_add]
        have hdN : U - L ≤ d * (U - L) := by
          calc
            _ = 1 * (U - L) := (Nat.one_mul _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ (show 1 ≤ d from hdpos)
        omega
      omega
    have hG' : c'.val.gcd q ≤ G := by
      rw [show c' = c * (↑u⁻¹ : ZMod q) from rfl, zmod_mul_gcd_eq_of_isUnit _ _ u⁻¹.isUnit]
      exact hG
    change ‖∑ x ∈ Finset.Ico L' U',
      inversePhase c ((d * x : ℕ) : ZMod q) * Complex.exp (Complex.I * ((κ / (d * x : ℕ) : ℝ) : ℂ))‖ ≤ B
    rw [Finset.sum_Ico_eq_sum_range]
    have hphase (x : ℕ) : inversePhase c ((d * x : ℕ) : ZMod q) = inversePhase c' (x : ZMod q) := by
      rw [Nat.cast_mul, ← hunit.unit_spec, inversePhase_unit_mul]
    simp only [hphase]
    simp only [Nat.cast_mul, Nat.cast_add, ← div_div]
    have hc := norm_weighted_inversePhase_le hL' c' (κ / d) hG' (N := U' - L')
    simp only [Nat.cast_add] at hc
    refine hc.trans ?_
    have hV : |κ / d| / (L' : ℝ) ≤ |κ| / L := by
      have hd' : 0 < (d : ℝ) := by exact_mod_cast hdpos
      rw [abs_div, abs_of_pos hd', div_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast hscale)
    change (H + ((U' - L' : ℕ) : ℝ) / q * M) * (1 + |κ / d| / L') ≤ _
    unfold B
    gcongr
  · have hzero (x : ℕ) : inversePhase c ((d * x : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_mul]
      exact inversePhase_nonunit_mul c _ _ hunit
    simp only [hzero, zero_mul, Finset.sum_const_zero, norm_zero]
    dsimp only [B, H, M]
    positivity

#print axioms norm_coprime_weighted_inversePhase_le

end Erdos1107Research
