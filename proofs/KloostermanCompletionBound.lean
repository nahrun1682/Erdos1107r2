import PrimeCorrelationCompletion
import TaylorKloosterman

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

private theorem taylor_eMod_eq_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    KloostermanFourthMoment.eMod q x = ZMod.stdAddChar x := by
  let a : ℤ := x.val
  have ha : (a : ZMod q) = x := by simp only [a, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ha, KloostermanFourthMoment.eMod_intCast, ZMod.stdAddChar_coe]
  unfold KloostermanFourthMoment.eC
  congr 1
  push_cast
  ring

private theorem completeKloosterman_eq_taylor {q : ℕ} [NeZero q] (c k : ZMod q) :
    completeKloosterman c k = KloostermanFourthMoment.kloosterman q k.val c.val := by
  simp only [completeKloosterman, KloostermanFourthMoment.kloosterman,
    KloostermanFourthMoment.kloostermanZMod, Int.cast_natCast, ZMod.natCast_zmod_val,
    taylor_eMod_eq_stdAddChar, add_comm]

/-- A complete bound uniform in the second frequency. The first frequency's
common divisor with the modulus is retained for estimating a correlation. -/
theorem norm_completeKloosterman_le_three_fourths {q : ℕ} [NeZero q] (c k : ZMod q) :
    ‖completeKloosterman c k‖ ≤
      2 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) *
        ((c.val.gcd q : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  rw [completeKloosterman_eq_taylor]
  refine (KloostermanFourthMoment.kloosterman_three_fourths_bound q k.val c.val).trans ?_
  rw [Int.gcd_natCast_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))
    (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))

/-- The off-diagonal incomplete correlation is bounded after removing its
complete mean. The bound applies to arbitrary positive moduli. -/
theorem incomplete_inverse_correlation_le_three_fourths {q : ℕ} [NeZero q]
    (X : ℕ) (c : ZMod q) (p₁ p₂ : (ZMod q)ˣ) :
    let d := inverseCorrelationFrequency c p₁ p₂
    ‖(∑ x ∈ Finset.range X,
        inversePhase c ((x : ZMod q) * (p₁ : ZMod q)) *
          conj (inversePhase c ((x : ZMod q) * (p₂ : ZMod q)))) -
      (X : ℂ) / q * completeKloosterman d 0‖ ≤
      (2 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) *
        ((d.val.gcd q : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) * (1 + Real.log q) := by
  dsimp only
  exact incomplete_inverse_correlation_le_log X c p₁ p₂ _ (by positivity)
    (fun k _ => norm_completeKloosterman_le_three_fourths _ (-k))

#print axioms norm_completeKloosterman_le_three_fourths
#print axioms incomplete_inverse_correlation_le_three_fourths

end Erdos1107Research
