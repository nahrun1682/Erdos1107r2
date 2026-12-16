import FactorPairReciprocity
import ReverseCorrelationPhase

namespace Erdos1107Research

private theorem stdAddChar_crt_symm_scaled {m r : ℕ}
    [NeZero m] [NeZero r] [NeZero (m * r)] (h : m.Coprime r) (k : ℕ) (x : ZMod m) (y : ZMod r) :
    ZMod.stdAddChar ((k : ZMod (m * r)) * (ZMod.chineseRemainder h).symm (x, y)) =
      ZMod.stdAddChar (reciprocalFactor m r h * (k : ZMod m) * x) *
      ZMod.stdAddChar (reciprocalFactor r m h.symm * (k : ZMod r) * y) := by
  let e := ZMod.chineseRemainder h
  have he : e ((k : ZMod (m * r)) * e.symm (x, y)) = ((k : ZMod m) * x, (k : ZMod r) * y) := by
    rw [map_mul, map_natCast, e.apply_symm_apply]
    rfl
  rw [stdAddChar_crt h, show ZMod.chineseRemainder h = e from rfl, he]
  simp only [mul_assoc]

/-- The exact form of the factor-pair phase when completing in b.
The constant residue at b is -1, so the smooth weight uses v - 1. -/
theorem factorPair_phase_reverse_inverse_weight {a b r : ℕ}
    [NeZero b] [NeZero r] [NeZero (a * b)] [NeZero (a * r)]
    [NeZero ((a * b) * r)] [NeZero (a * (b * r))] [NeZero (b * (a * r))]
    (hab : a.Coprime b) (har : a.Coprime r) (h : b.Coprime (a * r))
    (hqr : (a * b).Coprime r) (u : ZMod r) (k : ℕ) (v : ℤ) :
    ZMod.stdAddChar (reciprocalFactor (a * b) r hqr * (k : ZMod (a * b)) *
        signedCrtRoot (a * b) a b hab) *
      ZMod.stdAddChar (reciprocalFactor r (a * b) hqr.symm * (k : ZMod r) * u) *
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (v : ZMod (a * (b * r)))) =
      inversePhase ((k : ZMod (a * r)) * reversePhaseCoefficient har u) (b : ZMod (a * r)) *
        Complex.exp (Complex.I * (((2 * Real.pi * k * ((v : ℝ) - 1) / (a * r)) / b : ℝ) : ℂ)) := by
  let q := (a * b) * r
  let Q := b * (a * r)
  let e := ZMod.chineseRemainder hqr
  let e' := ZMod.chineseRemainder h
  let em := ZMod.chineseRemainder har
  let x := signedCrtRoot (a * b) a b hab
  let z := e.symm (x, u)
  have hQ : q = Q := by dsimp only [q, Q]; ac_rfl
  let f := ZMod.ringEquivCongr hQ
  have hv₁ : (z.val : ZMod (a * b)) = x :=
    congrArg Prod.fst ((chineseRemainder_val hqr z).symm.trans (e.apply_symm_apply _))
  have hv₂ : (z.val : ZMod r) = u :=
    congrArg Prod.snd ((chineseRemainder_val hqr z).symm.trans (e.apply_symm_apply _))
  have hparts : ((z.val : ZMod a), (z.val : ZMod b)) = (1, -1) := by
    change (z.val : ZMod a × ZMod b) = _
    rw [← map_natCast (ZMod.chineseRemainder hab), hv₁, signedCrtRoot_eq]
  have hva : (z.val : ZMod a) = 1 := congrArg Prod.fst hparts
  have hvb : (z.val : ZMod b) = -1 := congrArg Prod.snd hparts
  have hm : (z.val : ZMod (a * r)) = em.symm (1, u) := by
    apply em.injective
    rw [map_natCast, em.apply_symm_apply]
    exact Prod.ext hva hv₂
  have hf : f z = (z.val : ZMod Q) := by rw [← map_natCast f, ZMod.natCast_zmod_val]
  have hz : e' (f z) = (-1, em.symm (1, u)) := by
    rw [hf, map_natCast]
    exact Prod.ext hvb hm
  have hC : em.symm (1, u) + 1 = reversePhaseCoefficient har u := by
    apply em.injective
    rw [map_add, em.apply_symm_apply, map_one, show em (reversePhaseCoefficient har u) = (2, u + 1) from
      em.apply_symm_apply _]
    change ((1 : ZMod a) + 1, u + 1) = _
    rw [one_add_one_eq_two]
  have he' : e' ((k : ZMod Q) * (f z + 1)) = (0, (k : ZMod (a * r)) * reversePhaseCoefficient har u) := by
    rw [map_mul, map_natCast, map_add, hz, map_one]
    apply Prod.ext
    · change (k : ZMod b) * (-1 + 1) = 0
      ring
    · change (k : ZMod (a * r)) * (em.symm (1, u) + 1) = _
      rw [hC]
  have hnat : ZMod.stdAddChar ((k : ZMod q) * (v : ZMod q)) =
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (v : ZMod (a * (b * r)))) := by
    simpa only [map_mul, map_natCast, map_intCast] using
      (stdAddChar_modulus_congr (Nat.mul_assoc a b r) ((k : ZMod q) * (v : ZMod q))).symm
  have hmain : ZMod.stdAddChar ((k : ZMod q) * (z + (v : ZMod q))) =
      ZMod.stdAddChar (reciprocalFactor (a * b) r hqr * (k : ZMod (a * b)) * x) *
        ZMod.stdAddChar (reciprocalFactor r (a * b) hqr.symm * (k : ZMod r) * u) *
        ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (v : ZMod (a * (b * r)))) := by
    rw [mul_add, AddChar.map_add_eq_mul, hnat]
    rw [show ZMod.stdAddChar ((k : ZMod q) * z) = _ from stdAddChar_crt_symm_scaled hqr k x u]
  rw [← hmain]
  have htransfer : ZMod.stdAddChar ((k : ZMod Q) * (f z + (v : ZMod Q))) =
      ZMod.stdAddChar ((k : ZMod q) * (z + (v : ZMod q))) := by
    simpa only [f, map_mul, map_add, map_natCast, map_intCast] using
      stdAddChar_modulus_congr hQ ((k : ZMod q) * (z + (v : ZMod q)))
  rw [← htransfer, show (k : ZMod Q) * (f z + (v : ZMod Q)) =
    (k : ZMod Q) * (f z + 1) + (k : ZMod Q) * ((v : ZMod Q) - 1) by ring, AddChar.map_add_eq_mul]
  rw [stdAddChar_crt h ((k : ZMod Q) * (f z + 1)), show ZMod.chineseRemainder h = e' from rfl, he']
  have hphase : inversePhase ((k : ZMod (a * r)) * reversePhaseCoefficient har u) (b : ZMod (a * r)) =
      ZMod.stdAddChar (reciprocalFactor (a * r) b h.symm * (k : ZMod (a * r)) *
        reversePhaseCoefficient har u) := by
    let U := ZMod.unitOfCoprime b h
    rw [← show (U : ZMod (a * r)) = (b : ZMod (a * r)) from ZMod.coe_unitOfCoprime _ _, inversePhase_unit]
    congr 1
    change _ = (↑U⁻¹ : ZMod (a * r)) * (k : ZMod (a * r)) * reversePhaseCoefficient har u
    ring
  simp only [mul_zero, AddChar.map_zero_eq_one, one_mul, ← mul_assoc, hphase]
  congr 1
  rw [show (k : ZMod Q) * ((v : ZMod Q) - 1) = (((k : ℤ) * (v - 1) : ℤ) : ZMod Q) by
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast], ZMod.stdAddChar_coe]
  congr 1
  push_cast
  simp only [Q, Nat.cast_mul, div_eq_mul_inv, mul_inv]
  ring

#print axioms factorPair_phase_reverse_inverse_weight

end Erdos1107Research
