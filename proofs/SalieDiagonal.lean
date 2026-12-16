import SalieJacobi
import SalieRootFactors
import GaussQuadPinned

namespace Erdos1107Research

open scoped BigOperators

/-- The signed diagonal Salié formula of Iwaniec, with the inner sum indexed
by ordered coprime factor pairs. -/
theorem salie_diagonal_eval (q n : ℕ) [NeZero q] (hq : Odd q) (hn : n.Coprime q) :
    salieStandard q (n : ZMod q) (n : ZMod q) =
      ((if q % 4 = 1 then 1 else Complex.I) * (Real.sqrt q : ℂ)) * (jacobiSym n q : ℂ) *
      ∑ ab : coprimeFactorPairs q,
        ZMod.stdAddChar (2 * (n : ZMod q) *
          signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2) := by
  let b := ZMod.unitOfCoprime n hn
  let two := ZMod.unitOfCoprime 2 hq.coprime_two_left
  let u := two * b
  have hb : (b : ZMod q) = n := ZMod.coe_unitOfCoprime _ _
  have hu : (u : ZMod q) = 2 * (n : ZMod q) := by
    rw [Units.val_mul, hb, ZMod.coe_unitOfCoprime]
    rfl
  have hc : (u : ZMod q) ^ 2 = 4 * (n : ZMod q) * n := by rw [hu]; ring
  have hroot (x : ZMod q) : ((u : ZMod q) * x) ^ 2 = 4 * (n : ZMod q) * n ↔ x ^ 2 = 1 := by
    calc
      _ ↔ (u : ZMod q) ^ 2 * x ^ 2 = (u : ZMod q) ^ 2 * 1 := by rw [mul_pow, hc, mul_one]
      _ ↔ _ := by
        rw [pow_two, ← Units.val_mul]
        exact (u * u).isUnit.mul_right_inj
  let f (x : ZMod q) := ZMod.stdAddChar (2 * (n : ZMod q) * x)
  have hsum : (∑ y : ZMod q, if y ^ 2 = 4 * (n : ZMod q) * n then ZMod.stdAddChar y else 0) =
      ∑ ab : coprimeFactorPairs q,
        f (signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2) := by
    calc
      _ = ∑ x : ZMod q, if ((u : ZMod q) * x) ^ 2 = 4 * (n : ZMod q) * n then
          ZMod.stdAddChar ((u : ZMod q) * x) else 0 :=
        (Equiv.sum_comp u.mulLeft (fun y => if y ^ 2 = 4 * (n : ZMod q) * n then
          ZMod.stdAddChar y else 0)).symm
      _ = ∑ x : ZMod q, if x ^ 2 = 1 then f x else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [hroot]
        rw [hu]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact sum_square_roots_one_as_factors hq.coprime_two_left f
  have hsalie := salieStandard_eval q hq (n : ZMod q) b
  rw [hb] at hsalie
  change salieStandard q (n : ZMod q) (n : ZMod q) = standardGauss q n * _ at hsalie
  have hphase : standardGauss q 1 =
      (if q % 4 = 1 then 1 else Complex.I) * (Real.sqrt q : ℂ) := by
    simpa only [quadraticGauss, Nat.cast_one, one_mul] using std_quadraticGauss_odd_phase q hq
  rw [hsalie, standardGauss_scaling q hq n hn, hphase, hsum]
  ring

#print axioms salie_diagonal_eval

end Erdos1107Research
