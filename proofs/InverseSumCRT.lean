import SalieJacobi

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

def crtUnits {q r : ℕ} (h : q.Coprime r) :
    (ZMod (q * r))ˣ ≃* (ZMod q)ˣ × (ZMod r)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

def reciprocalFactor (q r : ℕ) (h : q.Coprime r) : ZMod q :=
  ↑(ZMod.unitOfCoprime r h.symm)⁻¹

private theorem mul_reciprocalFactor (q r : ℕ) (h : q.Coprime r) :
    (r : ZMod q) * reciprocalFactor q r h = 1 := by
  unfold reciprocalFactor
  rw [← ZMod.coe_unitOfCoprime r h.symm, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Split the standard character along the two projections of a coprime modulus. -/
theorem stdAddChar_crt {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (h : q.Coprime r) (z : ZMod (q * r)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar (reciprocalFactor q r h * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar (reciprocalFactor r q h.symm * (ZMod.chineseRemainder h z).2) := by
  let e := ZMod.chineseRemainder h
  let x := reciprocalFactor q r h * (e z).1
  let y := reciprocalFactor r q h.symm * (e z).2
  have hz : (↑(r * x.val + q * y.val : ℕ) : ZMod (q * r)) = z := by
    apply e.injective
    rw [map_natCast]
    apply Prod.ext
    · change (↑(r * x.val + q * y.val : ℕ) : ZMod q) = _
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
      exact (mul_assoc _ _ _).symm.trans (by rw [mul_reciprocalFactor, one_mul])
    · change (↑(r * x.val + q * y.val : ℕ) : ZMod r) = _
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]
      exact (mul_assoc _ _ _).symm.trans (by rw [mul_reciprocalFactor, one_mul])
  calc
    _ = ZMod.stdAddChar (↑(r * x.val + q * y.val : ℕ) : ZMod (q * r)) := congrArg _ hz.symm
    _ = _ := by rw [stdAddChar_crt_nat, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- A complete inverse sum with a weight on the units. -/
noncomputable def twistedInverseSum {q : ℕ} [NeZero q]
    (ω : (ZMod q)ˣ → ℂ) (a b : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ω u * ZMod.stdAddChar (a * (u : ZMod q) + b * (↑u⁻¹ : ZMod q))

/-- Coprime factorization of an inverse sum whenever the weight factors along CRT. -/
theorem twistedInverseSum_crt {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (h : q.Coprime r) (ω : (ZMod (q * r))ˣ → ℂ) (ωq : (ZMod q)ˣ → ℂ)
    (ωr : (ZMod r)ˣ → ℂ)
    (hω : ∀ u, ω u = ωq (crtUnits h u).1 * ωr (crtUnits h u).2) (a b : ℕ) :
    twistedInverseSum ω (a : ZMod (q * r)) (b : ZMod (q * r)) =
      twistedInverseSum ωq (reciprocalFactor q r h * a) (reciprocalFactor q r h * b) *
      twistedInverseSum ωr (reciprocalFactor r q h.symm * a) (reciprocalFactor r q h.symm * b) := by
  classical
  let E := crtUnits h
  let e := ZMod.chineseRemainder h
  let F (x : (ZMod q)ˣ) := ωq x * ZMod.stdAddChar
    ((reciprocalFactor q r h * (a : ZMod q)) * (x : ZMod q) +
      (reciprocalFactor q r h * (b : ZMod q)) * (↑x⁻¹ : ZMod q))
  let G (y : (ZMod r)ˣ) := ωr y * ZMod.stdAddChar
    ((reciprocalFactor r q h.symm * (a : ZMod r)) * (y : ZMod r) +
      (reciprocalFactor r q h.symm * (b : ZMod r)) * (↑y⁻¹ : ZMod r))
  have hcast (n : ℕ) : (n : ZMod q × ZMod r) = ((n : ZMod q), (n : ZMod r)) := rfl
  have hval (u : (ZMod (q * r))ˣ) : e (u : ZMod (q * r)) =
      ((↑(E u).1 : ZMod q), (↑(E u).2 : ZMod r)) := rfl
  have hinv (u : (ZMod (q * r))ˣ) : e (↑u⁻¹ : ZMod (q * r)) =
      ((↑(E u).1⁻¹ : ZMod q), (↑(E u).2⁻¹ : ZMod r)) := by
    rw [hval, map_inv]
    rfl
  calc
    _ = ∑ u : (ZMod (q * r))ˣ, F (E u).1 * G (E u).2 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [hω, stdAddChar_crt h]
      rw [show ZMod.chineseRemainder h = e from rfl, map_add e, map_mul e, map_mul e,
        map_natCast e a, map_natCast e b, hval, hinv, hcast a, hcast b]
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, F, G, E, mul_add, mul_assoc]
      ring
    _ = ∑ p : (ZMod q)ˣ × (ZMod r)ˣ, F p.1 * G p.2 :=
      Equiv.sum_comp E.toEquiv (fun p => F p.1 * G p.2)
    _ = _ := by
      change _ = (∑ x, F x) * (∑ y, G y)
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      simp only [Finset.mul_sum]

#print axioms stdAddChar_crt
#print axioms twistedInverseSum_crt

end Erdos1107Research
