import HalfWeightInverseSum
import SalieDiagonal

namespace Erdos1107Research

open scoped BigOperators

private theorem jacobiUnit_unitOfCoprime {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    jacobiUnit q (ZMod.unitOfCoprime a h) = (jacobiSym a q : ℂ) := by
  change (jacobiSym ((↑(ZMod.unitOfCoprime a h) : ZMod q).val : ℤ) q : ℂ) = _
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

private theorem jacobiUnit_inv_unitOfCoprime {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    jacobiUnit q (ZMod.unitOfCoprime a h)⁻¹ = (jacobiSym a q : ℂ) := by
  let u := ZMod.unitOfCoprime a h
  have hu : jacobiUnit q u = (jacobiSym a q : ℂ) := jacobiUnit_unitOfCoprime h
  have hgcd : (a : ℤ).gcd q = 1 := by rw [Int.gcd_natCast_natCast]; exact h
  have hs : jacobiUnit q u * jacobiUnit q u = 1 := by
    rw [hu, ← Int.cast_mul, ← pow_two, jacobiSym.sq_one hgcd, Int.cast_one]
  change jacobiUnit q u⁻¹ = _
  calc
    _ = jacobiUnit q u⁻¹ * (jacobiUnit q u * jacobiUnit q u) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, hu]

/-- The signed Salié evaluation after scaling the diagonal argument by the
inverse of the other modulus. -/
theorem salie_diagonal_rescaled {q r n : ℕ} [NeZero q]
    (h : q.Coprime r) (hq : Odd q) (hn : n.Coprime q) :
    salieStandard q (reciprocalFactor q r h * n) (reciprocalFactor q r h * n) =
      ((if q % 4 = 1 then 1 else Complex.I) * (Real.sqrt q : ℂ)) *
        (jacobiSym ((n * r : ℕ) : ℤ) q : ℂ) *
        ∑ ab : coprimeFactorPairs q,
          ZMod.stdAddChar (2 * (reciprocalFactor q r h * (n : ZMod q)) *
            signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2) := by
  let u := (ZMod.unitOfCoprime r h.symm)⁻¹ * ZMod.unitOfCoprime n hn
  let m := (u : ZMod q).val
  have hm : (m : ZMod q) = reciprocalFactor q r h * n := by
    rw [ZMod.natCast_zmod_val, Units.val_mul, ZMod.coe_unitOfCoprime]
    rfl
  have hcop : m.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit)
  have hjac : (jacobiSym (m : ℤ) q : ℂ) = (jacobiSym ((n * r : ℕ) : ℤ) q : ℂ) := by
    change jacobiUnit q u = _
    dsimp only [u]
    rw [map_mul, jacobiUnit_inv_unitOfCoprime, jacobiUnit_unitOfCoprime, Nat.cast_mul,
      jacobiSym.mul_left, Int.cast_mul, mul_comm]
  rw [← hm, salie_diagonal_eval _ m hq hcop, hjac]

/-- Diagonal half-weight inverse sums with the odd part expanded as a sum over
coprime factor pairs. This is the factor-pair form of Iwaniec's (3.9). -/
theorem halfWeightInverseSum_diagonal {q r n : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (j : ℕ) (h : q.Coprime r) (hq : Odd q) (hr : 4 ∣ r) (hn : n.Coprime q) :
    halfWeightInverseSum j (q * r) n n =
      ((if q % 4 = 1 then 1 else Complex.I) * (Real.sqrt q : ℂ)) *
        (jacobiSym ((n * r : ℕ) : ℤ) q : ℂ) *
        (∑ ab : coprimeFactorPairs q,
          ZMod.stdAddChar (2 * (reciprocalFactor q r h * (n : ZMod q)) *
            signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2)) *
        halfWeightInverseSum (j + (if q % 4 = 1 then 0 else 2)) r
          (reciprocalFactor r q h.symm * n) (reciprocalFactor r q h.symm * n) := by
  rw [halfWeightInverseSum_crt j n n h hq hr, salie_diagonal_rescaled h hq hn]

#print axioms halfWeightInverseSum_diagonal

end Erdos1107Research
