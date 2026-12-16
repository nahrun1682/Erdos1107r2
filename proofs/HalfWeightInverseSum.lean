import InverseSumCRT

namespace Erdos1107Research

open scoped BigOperators

private def halfWeightFactor (j c d : ℕ) : ℂ :=
  (jacobiSym c d : ℂ) * (if d % 4 = 1 then 1 else -Complex.I) ^ j

private theorem jacobi_num_four_mul (s d : ℕ) (hd : Odd d) :
    jacobiSym (↑(4 * s) : ℤ) d = jacobiSym s d := by
  have h : (2 : ℤ).gcd d = 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
    exact hd.coprime_two_left
  have h4 := jacobiSym.sq_one' h
  push_cast
  rw [jacobiSym.mul_left, show (4 : ℤ) = 2 ^ 2 by decide, h4, one_mul]

private theorem jacobi_denominator_period {r d : ℕ} (hr : 4 ∣ r) (hd : Odd d) :
    jacobiSym r d = jacobiSym r (d % r) := by
  obtain ⟨s, rfl⟩ := hr
  have h2 : 2 ∣ 4 * s := ⟨2 * s, by omega⟩
  have hd' : Odd (d % (4 * s)) := Nat.odd_iff.mpr (by
    rw [Nat.mod_mod_of_dvd _ h2]
    exact Nat.odd_iff.mp hd)
  rw [jacobi_num_four_mul s d hd, jacobi_num_four_mul s _ hd']
  exact jacobiSym.mod_right' s hd

private theorem halfWeightFactor_crt (j : ℕ) {q r d : ℕ}
    (hq : Odd q) (hr : 4 ∣ r) (hd : Odd d) :
    halfWeightFactor j (q * r) d =
      (jacobiSym ((d % q : ℕ) : ℤ) q : ℂ) *
        halfWeightFactor (j + (if q % 4 = 1 then 0 else 2)) r (d % r) := by
  have hqr := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hq) (Nat.odd_iff.mp hd)).symm
  rw [jacobiSym.mod_left (d : ℤ) q, ← Int.natCast_mod] at hqr
  simp only [halfWeightFactor, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul,
    jacobi_denominator_period hr hd, Nat.mod_mod_of_dvd _ hr]
  rw [hqr]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hq) with hq1 | hq3 <;>
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hd) with hd1 | hd3
  · simp [hq1, hd1]
  · simp [hq1, hd3, mul_assoc]
  · simp [hq3, hd1]
  · simp [hq3, hd3, pow_add, Complex.I_sq]
    ring

/-- Complete inverse sum with the theta multiplier of weight j / 2. -/
noncomputable def halfWeightInverseSum (j c : ℕ) [NeZero c] (a b : ZMod c) : ℂ :=
  twistedInverseSum (fun u => halfWeightFactor j c (u : ZMod c).val) a b

/-- Iwaniec's splitting formula for the odd factor and the factor divisible by four.
The weight index shift is written as addition modulo four. -/
theorem halfWeightInverseSum_crt {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (j a b : ℕ) (h : q.Coprime r) (hq : Odd q) (hr : 4 ∣ r) :
    halfWeightInverseSum j (q * r) a b =
      salieStandard q (reciprocalFactor q r h * a) (reciprocalFactor q r h * b) *
      halfWeightInverseSum (j + (if q % 4 = 1 then 0 else 2)) r
        (reciprocalFactor r q h.symm * a) (reciprocalFactor r q h.symm * b) := by
  unfold halfWeightInverseSum
  refine twistedInverseSum_crt h _ (jacobiUnit q) _ (fun u => ?_) a b
  let d := (u : ZMod (q * r)).val
  let e := ZMod.chineseRemainder h
  have he : e (u : ZMod (q * r)) = (d : ZMod q × ZMod r) := by
    rw [← map_natCast e d, ZMod.natCast_zmod_val]
  have hx : ((crtUnits h u).1 : ZMod q).val = d % q := by
    have hval : ((crtUnits h u).1 : ZMod q) = (d : ZMod q) := congrArg Prod.fst he
    rw [hval, ZMod.val_natCast]
  have hy : ((crtUnits h u).2 : ZMod r).val = d % r := by
    have hval : ((crtUnits h u).2 : ZMod r) = (d : ZMod r) := congrArg Prod.snd he
    rw [hval, ZMod.val_natCast]
  have hco : d.Coprime (q * r) := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit)
  have h2 : 2 ∣ q * r := (dvd_trans (by decide : 2 ∣ 4) hr).trans (dvd_mul_left r q)
  have hd : Odd d := Nat.coprime_two_right.mp (hco.coprime_dvd_right h2)
  change halfWeightFactor j (q * r) d =
    (jacobiSym (((crtUnits h u).1 : ZMod q).val : ℤ) q : ℂ) *
      halfWeightFactor (j + (if q % 4 = 1 then 0 else 2)) r ((crtUnits h u).2 : ZMod r).val
  rw [hx, hy]
  exact halfWeightFactor_crt j hq hr hd

#print axioms halfWeightInverseSum_crt

/-- The half-weight sum at the residual modulus has the trivial unit-count bound. -/
theorem norm_halfWeightInverseSum_le_modulus (j r : ℕ) [NeZero r] (a b : ZMod r) :
    ‖halfWeightInverseSum j r a b‖ ≤ (r : ℝ) := by
  unfold halfWeightInverseSum twistedInverseSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : (ZMod r)ˣ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
      have hJ : ‖(jacobiSym r (u : ZMod r).val : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy (r : ℤ) (u : ZMod r).val with h | h | h <;> simp [h]
      unfold halfWeightFactor
      rw [norm_mul, norm_pow]
      split_ifs <;> simpa only [norm_one, norm_neg, Complex.norm_I, one_pow, mul_one] using hJ
    _ = (Nat.totient r : ℝ) := by simp [ZMod.card_units_eq_totient]
    _ ≤ _ := by exact_mod_cast Nat.totient_le r

#print axioms norm_halfWeightInverseSum_le_modulus

end Erdos1107Research
