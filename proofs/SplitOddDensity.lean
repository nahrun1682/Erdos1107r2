import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite local density for the fixed ternary forms with coefficients 25 and 125.
This proves the split-prime lower bound used in Blomer, Acta Arith. 114 (2004), Lemma 3.2(b),
in the needed case at 5, including prime powers and inputs divisible by 5.
-/

namespace Erdos1107Research

private theorem neg_one_square_mod_five_pow (k : ℕ) :
    ∃ z : ℤ, z ≡ 2 [ZMOD 5] ∧ z ^ 2 ≡ -1 [ZMOD (5 : ℤ) ^ (k + 1)] := by
  induction k with
  | zero => exact ⟨2, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨z, hz, hz2⟩ := ih
    let M : ℤ := 5 ^ (k + 1)
    have hM : M = 5 * 5 ^ k := by simp [M, pow_succ']
    have hM' : (5 : ℤ) ^ (k + 1 + 1) = 5 * M := by
      simp [M, pow_succ']
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hz2
    have hzmod : z % 5 = 2 := hz
    obtain ⟨j, hj⟩ : ∃ j : ℤ, z = 2 + 5 * j := ⟨z / 5, by omega⟩
    have hdelta : 4 * M * d ≡ 0 [ZMOD 5] := by
      apply Int.modEq_zero_iff_dvd.mpr
      refine ⟨4 * 5 ^ k * d, ?_⟩
      rw [hM]
      ring
    refine ⟨z + 4 * M * d, by simpa using hz.add hdelta, ?_⟩
    rw [hM']
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(-3 - 8 * j) * d - 16 * 5 ^ k * d ^ 2, ?_⟩
    calc
      -1 - (z + 4 * M * d) ^ 2 =
        (-1 - z ^ 2) - 8 * M * d * z - 16 * M ^ 2 * d ^ 2 := by ring
      _ = _ := by
        change -1 - z ^ 2 = M * d at hd
        rw [hd, hj, hM]
        ring

/-- The linear factors of a split binary summand give a distinct solution for each
first coordinate and each unit in the first linear factor. -/
private theorem split_solution {R : Type*} [CommRing R] (a n x i h : R)
    (hi : i ^ 2 = -1) (hh : (2 : R) * h = 1) (u : Rˣ) :
    ∃ yz : R × R, a * x ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 = n ∧ yz.1 + i * yz.2 = ↑u := by
  let v : R := (↑u⁻¹ : R) * (n - a * x ^ 2)
  let y : R := ((u : R) + v) * h
  let z : R := i * (v - (u : R)) * h
  have hplus : y + i * z = (u : R) := by
    calc
      y + i * z = ((u : R) + v) * h + i ^ 2 * (v - (u : R)) * h := by
        dsimp [y, z]
        ring
      _ = (2 * h) * (u : R) := by rw [hi]; ring
      _ = (u : R) := by rw [hh, one_mul]
  have hminus : y - i * z = v := by
    calc
      y - i * z = ((u : R) + v) * h - i ^ 2 * (v - (u : R)) * h := by
        dsimp [y, z]
        ring
      _ = (2 * h) * v := by rw [hi]; ring
      _ = v := by rw [hh, one_mul]
  refine ⟨(y, z), ?_, hplus⟩
  calc
    a * x ^ 2 + y ^ 2 + z ^ 2 = a * x ^ 2 + (y + i * z) * (y - i * z) := by
      rw [show (y + i * z) * (y - i * z) = y ^ 2 - i ^ 2 * z ^ 2 by ring, hi]
      ring
    _ = n := by
      rw [hplus, hminus]
      dsimp [v]
      rw [← mul_assoc, Units.mul_inv, one_mul]
      ring

abbrev RepsAtFive (m : ℕ) (a n : ZMod m) :=
  {t : ZMod m × ZMod m × ZMod m // a * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n}

/-- There are at least `4 * 5 ^ (2 * k + 1)` solutions modulo `5 ^ (k + 1)`.
After division by `5 ^ (2 * (k + 1))`, this gives the lower density `4 / 5`. -/
theorem five_power_count_lower (a n : ℤ) (k : ℕ) :
    5 ^ (k + 1) * (5 ^ k * 4) ≤
      Fintype.card (RepsAtFive (5 ^ (k + 1)) (a : ZMod (5 ^ (k + 1)))
        (n : ZMod (5 ^ (k + 1)))) := by
  classical
  let m : ℕ := 5 ^ (k + 1)
  let R := ZMod m
  let : NeZero m := ⟨by dsimp [m]; positivity⟩
  obtain ⟨z, _, hz⟩ := neg_one_square_mod_five_pow k
  let i : R := (z : ZMod m)
  have hi : i ^ 2 = -1 := by
    have he := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (by simpa [m] using hz)
    simpa [i] using he
  have h2 : IsUnit ((2 : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr ((by decide : Nat.Coprime 2 5).pow_right _)
  obtain ⟨h, hh⟩ := h2.exists_right_inv
  have witness (u : R × Rˣ) :=
    split_solution (a : ZMod m) (n : ZMod m) u.1 i h hi hh u.2
  let embed (u : R × Rˣ) : RepsAtFive m (a : ZMod m) (n : ZMod m) :=
    ⟨(u.1, (witness u).choose), (witness u).choose_spec.1⟩
  have hInjective : Function.Injective embed := by
    intro u v huv
    have hx := congrArg (fun t : RepsAtFive m (a : ZMod m) (n : ZMod m) => t.val.1) huv
    have hu := congrArg (fun t : RepsAtFive m (a : ZMod m) (n : ZMod m) =>
      t.val.2.1 + i * t.val.2.2) huv
    change (witness u).choose.1 + i * (witness u).choose.2 =
      (witness v).choose.1 + i * (witness v).choose.2 at hu
    rw [(witness u).choose_spec.2, (witness v).choose_spec.2] at hu
    exact Prod.ext hx (Units.ext hu)
  have hcard := Fintype.card_le_of_injective embed hInjective
  simpa only [R, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient,
    m, Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)] using hcard

#print axioms five_power_count_lower

end Erdos1107Research
