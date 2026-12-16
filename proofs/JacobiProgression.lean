import InverseSumCompletion
import JacobiFourierCRT

namespace Erdos1107Research

open scoped BigOperators ZMod

private theorem dft_translate {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a k : ZMod q) :
    𝓕 (fun x => f (x + a)) k = ZMod.stdAddChar (a * k) * 𝓕 f k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => ?_)
  change ZMod.stdAddChar (-(x * k)) * f (x + a) =
    ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-((x + a) * k)) * f (x + a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, show a * k + -((x + a) * k) = -(x * k) by ring]

private theorem dft_jacobiSymbol {q : ℕ} [NeZero q] (k : ZMod q) :
    𝓕 (fun x : ZMod q => (jacobiSym (x.val : ℤ) q : ℂ)) k = jacobiFourierSum q (-k) := by
  simp only [ZMod.dft_apply, smul_eq_mul, jacobiFourierSum, mul_neg, mul_comm]

/-- A Pólya–Vinogradov bound for a Jacobi sum along a progression whose step
is coprime to the odd squarefree modulus. -/
theorem norm_jacobi_progression_sum_le {q : ℕ} [NeZero q] (hq : 1 < q) (ho : Odd q) (hs : Squarefree q)
    (A D X : ℕ) (hD : D.Coprime q) :
    ‖∑ i ∈ Finset.range X, (jacobiSym ((D * i + A : ℕ) : ℤ) q : ℂ)‖ ≤
      Real.sqrt q * (1 + Real.log q) := by
  let f (x : ZMod q) := (jacobiSym (x.val : ℤ) q : ℂ)
  let u := ZMod.unitOfCoprime D hD
  let g (x : ZMod q) := f ((u : ZMod q) * x + (A : ZMod q))
  obtain ⟨hK, hz⟩ := jacobiFourierSum_squarefree_estimates q ho hs
  have hdf (k : ZMod q) : 𝓕 g k =
      ZMod.stdAddChar ((A : ZMod q) * (↑u⁻¹ : ZMod q) * k) *
        jacobiFourierSum q (-(↑u⁻¹ * k)) := by
    change 𝓕 (fun x => (fun y => f (y + (A : ZMod q))) ((u : ZMod q) * x)) k = _
    rw [ZMod.dft_comp_unitMul (fun y => f (y + (A : ZMod q))) u k, dft_translate, mul_assoc]
    congr 1
    exact dft_jacobiSymbol _
  have hmean : ∑ x : ZMod q, g x = 0 := by
    rw [← ZMod.dft_apply_zero, hdf]
    simp only [mul_zero, neg_zero, hz (by omega : q ≠ 1), AddChar.map_zero_eq_one]
  have hnorm (k : ZMod q) : ‖𝓕 g k‖ ≤ Real.sqrt q := by
    rw [hdf, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul]
    exact hK _
  have hsum := incompletePeriodic_le_log X g (Real.sqrt q) (Real.sqrt_nonneg _) (fun k _ => hnorm k)
  rw [hmean, mul_zero, sub_zero] at hsum
  have ha (i : ℕ) : (u : ZMod q) * (i : ZMod q) + (A : ZMod q) = (↑(D * i + A : ℕ) : ZMod q) := by
    rw [show (u : ZMod q) = (D : ZMod q) from ZMod.coe_unitOfCoprime _ _, Nat.cast_add, Nat.cast_mul]
  have hg (i : ℕ) : g (i : ZMod q) = (jacobiSym ((D * i + A : ℕ) : ℤ) q : ℂ) := by
    change (jacobiSym (((u : ZMod q) * (i : ZMod q) + (A : ZMod q)).val : ℤ) q : ℂ) = _
    rw [ha, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]
  simpa only [hg] using hsum

#print axioms norm_jacobi_progression_sum_le

end Erdos1107Research
