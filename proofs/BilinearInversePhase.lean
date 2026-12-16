import InverseSumCRT

namespace Erdos1107Research

open scoped ComplexConjugate

/-- The CRT residue with components 1, -1, and s in the three factors. -/
def ternaryCrtResidue {a b r : ℕ} (h : a.Coprime (b * r)) (hbr : b.Coprime r)
    (s : ZMod r) : ZMod (a * (b * r)) :=
  (ZMod.chineseRemainder h).symm (1, (ZMod.chineseRemainder hbr).symm (-1, s))

/-- The CRT coefficient left at b and r after subtracting the constant
residue 1 at a. -/
def bilinearPhaseCoefficient {b r : ℕ} (hbr : b.Coprime r) (s : ZMod r) : ZMod (b * r) :=
  (ZMod.chineseRemainder hbr).symm (-2, s - 1)

/-- Reciprocity in the bilinear phase. For fixed b, r and s the oscillatory
factor depends on a through its inverse modulo br. The second factor depends
smoothly on the product abr when written as a complex exponential. -/
theorem stdAddChar_ternaryCrt_residue {a b r : ℕ}
    [NeZero a] [NeZero (b * r)] [NeZero (a * (b * r))]
    (h : a.Coprime (b * r)) (hbr : b.Coprime r) (s : ZMod r) (k : ℕ) (v : ℤ) :
    ZMod.stdAddChar ((k : ZMod (a * (b * r))) *
      (ternaryCrtResidue h hbr s + (v : ZMod (a * (b * r))))) =
      ZMod.stdAddChar (reciprocalFactor (b * r) a h.symm * (k : ZMod (b * r)) *
        bilinearPhaseCoefficient hbr s) *
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * ((v : ZMod (a * (b * r))) + 1)) := by
  let e := ZMod.chineseRemainder h
  let f := ZMod.chineseRemainder hbr
  let z := ternaryCrtResidue h hbr s
  let c := bilinearPhaseCoefficient hbr s
  have hz : e z = (1, f.symm (-1, s)) := e.apply_symm_apply _
  have hc : f.symm (-1, s) - 1 = c := by
    apply f.injective
    rw [map_sub, f.apply_symm_apply, map_one, show c = f.symm (-2, s - 1) from rfl, f.apply_symm_apply]
    change ((-1 : ZMod b) - 1, s - 1) = (-2, s - 1)
    congr 1
    ring
  have he : e ((k : ZMod (a * (b * r))) * (z - 1)) =
      (0, (k : ZMod (b * r)) * c) := by
    rw [map_mul, map_natCast, map_sub, hz, map_one]
    apply Prod.ext
    · change (k : ZMod a) * (1 - 1) = 0
      rw [sub_self, mul_zero]
    · change (k : ZMod (b * r)) * (f.symm (-1, s) - 1) = (k : ZMod (b * r)) * c
      rw [hc]
  have hs : (k : ZMod (a * (b * r))) * (z + (v : ZMod (a * (b * r)))) =
      (k : ZMod (a * (b * r))) * (z - 1) + (k : ZMod (a * (b * r))) * ((v : ZMod (a * (b * r))) + 1) := by
    ring
  change ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (z + (v : ZMod (a * (b * r))))) = _
  rw [hs, AddChar.map_add_eq_mul, stdAddChar_crt h ((k : ZMod (a * (b * r))) * (z - 1))]
  change _ * ZMod.stdAddChar _ = _
  rw [show ZMod.chineseRemainder h = e from rfl, he]
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, ← mul_assoc, c]

#print axioms stdAddChar_ternaryCrt_residue

private theorem stdAddChar_conj {m : ℕ} [NeZero m] (x : ZMod m) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- The coefficient in the correlation of two prime-dilated inverse phases.
The two dilations may be any units of the same modulus. -/
theorem stdAddChar_inverse_correlation {m : ℕ} [NeZero m] (c : ZMod m) (a p₁ p₂ : (ZMod m)ˣ) :
    ZMod.stdAddChar (c * (↑(a * p₁)⁻¹ : ZMod m)) *
      conj (ZMod.stdAddChar (c * (↑(a * p₂)⁻¹ : ZMod m))) =
      ZMod.stdAddChar
        ((c * ((p₂ : ZMod m) - (p₁ : ZMod m)) * (↑(p₁ * p₂)⁻¹ : ZMod m)) * (↑a⁻¹ : ZMod m)) := by
  have h₁ : (p₂ : ZMod m) * (↑(p₁ * p₂)⁻¹ : ZMod m) = (↑p₁⁻¹ : ZMod m) := by
    rw [mul_inv_rev, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have h₂ : (p₁ : ZMod m) * (↑(p₁ * p₂)⁻¹ : ZMod m) = (↑p₂⁻¹ : ZMod m) := by
    rw [mul_comm p₁ p₂, mul_inv_rev, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hsub : (↑p₁⁻¹ : ZMod m) - (↑p₂⁻¹ : ZMod m) =
      ((p₂ : ZMod m) - (p₁ : ZMod m)) * (↑(p₁ * p₂)⁻¹ : ZMod m) := by
    rw [sub_mul, h₁, h₂]
  have hprod (p : (ZMod m)ˣ) : (↑(a * p)⁻¹ : ZMod m) = (↑p⁻¹ : ZMod m) * (↑a⁻¹ : ZMod m) := by
    rw [mul_inv_rev, Units.val_mul]
  rw [stdAddChar_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, hprod p₁, hprod p₂]
  congr 1
  rw [← mul_assoc c, ← mul_assoc c, ← sub_mul, ← mul_sub, hsub]
  ring

#print axioms stdAddChar_inverse_correlation

end Erdos1107Research
