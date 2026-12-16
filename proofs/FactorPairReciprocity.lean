import BilinearInversePhase
import SalieRootFactors

namespace Erdos1107Research

private lemma chineseRemainder_val {a b : ℕ} [NeZero (a * b)] (h : a.Coprime b)
    (z : ZMod (a * b)) :
    ZMod.chineseRemainder h z = ((z.val : ZMod a), (z.val : ZMod b)) := by
  calc
    _ = ZMod.chineseRemainder h (z.val : ZMod (a * b)) :=
      congrArg _ (ZMod.natCast_zmod_val z).symm
    _ = _ := map_natCast _ _

private lemma signedCrtRoot_eq {a b : ℕ} [NeZero (a * b)] (h : a.Coprime b) :
    ZMod.chineseRemainder h (signedCrtRoot (a * b) a b h) = (1, -1) := by
  rw [chineseRemainder_val]
  exact Prod.ext (signedCrtRoot_spec h rfl).2.1 (signedCrtRoot_spec h rfl).2.2

private lemma ternaryCrtResidue_assoc {a b r : ℕ}
    [NeZero (a * b)] [NeZero (a * (b * r))] [NeZero (b * r)]
    (hab : a.Coprime b) (hbr : b.Coprime r) (h : a.Coprime (b * r))
    (hqr : (a * b).Coprime r) (s : ZMod r) :
    ZMod.ringEquivCongr (Nat.mul_assoc a b r).symm (ternaryCrtResidue h hbr s) =
      (ZMod.chineseRemainder hqr).symm (signedCrtRoot (a * b) a b hab, s) := by
  let z := ternaryCrtResidue h hbr s
  let E := ZMod.ringEquivCongr (Nat.mul_assoc a b r).symm
  let f := ZMod.chineseRemainder hbr
  have hz : ((z.val : ZMod a), (z.val : ZMod (b * r))) = (1, f.symm (-1, s)) :=
    (chineseRemainder_val h z).symm.trans ((ZMod.chineseRemainder h).apply_symm_apply _)
  have ha : (z.val : ZMod a) = 1 := congrArg Prod.fst hz
  have hbr' : (z.val : ZMod (b * r)) = f.symm (-1, s) := congrArg Prod.snd hz
  have hrVals : ((z.val : ZMod b), (z.val : ZMod r)) = (-1, s) := by
    change (z.val : ZMod b × ZMod r) = (-1, s)
    rw [← map_natCast f, hbr', f.apply_symm_apply]
  have hb : (z.val : ZMod b) = -1 := congrArg Prod.fst hrVals
  have hr : (z.val : ZMod r) = s := congrArg Prod.snd hrVals
  have hE : E z = (z.val : ZMod ((a * b) * r)) := by
    rw [← map_natCast E, ZMod.natCast_zmod_val]
  change E z = _
  apply (ZMod.chineseRemainder hqr).injective
  rw [hE, map_natCast, RingEquiv.apply_symm_apply]
  apply Prod.ext
  · change (z.val : ZMod (a * b)) = signedCrtRoot (a * b) a b hab
    apply (ZMod.chineseRemainder hab).injective
    rw [map_natCast, signedCrtRoot_eq]
    exact Prod.ext ha hb
  · exact hr

private lemma stdAddChar_modulus_congr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) (x : ZMod m) :
    ZMod.stdAddChar (ZMod.ringEquivCongr h x) = ZMod.stdAddChar x := by
  subst n
  rw [ZMod.ringEquivCongr_refl_apply]

/-- Combine the odd-modulus factor-pair phase, one residual frequency at r,
and the diagonal weight. Reciprocity puts the dependence on the factor a
in an inverse phase modulo br and a smooth factor of abr. -/
theorem factorPair_phase_reciprocity {a b r : ℕ}
    [NeZero a] [NeZero r] [NeZero (a * b)] [NeZero (b * r)]
    [NeZero ((a * b) * r)] [NeZero (a * (b * r))]
    (hab : a.Coprime b) (hbr : b.Coprime r) (h : a.Coprime (b * r))
    (hqr : (a * b).Coprime r) (s : ZMod r) (k : ℕ) (v : ℤ) :
    ZMod.stdAddChar (reciprocalFactor (a * b) r hqr * (k : ZMod (a * b)) *
        signedCrtRoot (a * b) a b hab) *
      ZMod.stdAddChar (reciprocalFactor r (a * b) hqr.symm * (k : ZMod r) * s) *
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (v : ZMod (a * (b * r)))) =
      ZMod.stdAddChar (reciprocalFactor (b * r) a h.symm * (k : ZMod (b * r)) *
        bilinearPhaseCoefficient hbr s) *
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * ((v : ZMod (a * (b * r))) + 1)) := by
  let q := a * b
  let z := ternaryCrtResidue h hbr s
  let E := ZMod.ringEquivCongr (Nat.mul_assoc a b r).symm
  let e := ZMod.chineseRemainder hqr
  let w := e.symm (signedCrtRoot q a b hab, s)
  have hE : E z = w := ternaryCrtResidue_assoc hab hbr h hqr s
  have hphase : ZMod.stdAddChar ((k : ZMod (a * (b * r))) * z) =
      ZMod.stdAddChar (reciprocalFactor q r hqr * (k : ZMod q) * signedCrtRoot q a b hab) *
      ZMod.stdAddChar (reciprocalFactor r q hqr.symm * (k : ZMod r) * s) := by
    calc
      _ = ZMod.stdAddChar (E ((k : ZMod (a * (b * r))) * z)) :=
        (stdAddChar_modulus_congr (Nat.mul_assoc a b r).symm _).symm
      _ = ZMod.stdAddChar ((k : ZMod (q * r)) * w) := by rw [map_mul, map_natCast, hE]
      _ = _ := by
        rw [stdAddChar_crt hqr, show ZMod.chineseRemainder hqr = e from rfl, map_mul e, map_natCast e,
          show e w = (signedCrtRoot q a b hab, s) from e.apply_symm_apply _]
        change ZMod.stdAddChar (reciprocalFactor q r hqr * ((k : ZMod q) * signedCrtRoot q a b hab)) *
          ZMod.stdAddChar (reciprocalFactor r q hqr.symm * ((k : ZMod r) * s)) = _
        rw [mul_assoc, mul_assoc]
  rw [← hphase, ← AddChar.map_add_eq_mul, ← mul_add]
  exact stdAddChar_ternaryCrt_residue h hbr s k v

#print axioms factorPair_phase_reciprocity

end Erdos1107Research
