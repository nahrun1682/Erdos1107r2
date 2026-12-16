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

private theorem card_coprimeFactorPairs_le (q : ℕ) [NeZero q] :
    (coprimeFactorPairs q).card ≤ q.divisors.card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro ab hab
    have h := (mem_coprimeFactorPairs ab).mp hab
    exact Nat.mem_divisors.mpr ⟨⟨ab.2, h.1.symm⟩, NeZero.ne q⟩
  · intro ab hab cd hcd he
    have ha := (mem_coprimeFactorPairs ab).mp hab
    have hb := (mem_coprimeFactorPairs cd).mp hcd
    have hab0 : ab.1 * ab.2 ≠ 0 := by rw [ha.1]; exact NeZero.ne q
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (left_ne_zero_of_mul hab0))
    rw [ha.1, he, hb.1]

/-- Bound the odd factor by its signed factor-pair expansion, and the
residual factor by its unit count. This suffices for the large-r tail. -/
theorem norm_halfWeightInverseSum_diagonal_le {q r n : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (j : ℕ) (h : q.Coprime r) (hq : Odd q) (hr : 4 ∣ r) (hn : n.Coprime q) :
    ‖halfWeightInverseSum j (q * r) n n‖ ≤ Real.sqrt q * (q.divisors.card : ℝ) * r := by
  have hphase : ‖(if q % 4 = 1 then 1 else Complex.I : ℂ)‖ = 1 := by
    split_ifs <;> simp
  have hJ : ‖(jacobiSym ((n * r : ℕ) : ℤ) q : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy ((n * r : ℕ) : ℤ) q with h | h | h <;> rw [h] <;> simp
  let F (ab : coprimeFactorPairs q) := ZMod.stdAddChar
    (2 * (reciprocalFactor q r h * (n : ZMod q)) *
      signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2)
  have hsum : ‖∑ ab : coprimeFactorPairs q, F ab‖ ≤ (q.divisors.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ = ((coprimeFactorPairs q).card : ℝ) := by simp [F, ZMod.stdAddChar_apply, Circle.norm_coe]
      _ ≤ _ := by exact_mod_cast card_coprimeFactorPairs_le q
  rw [halfWeightInverseSum_diagonal j h hq hr hn]
  simp only [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt q * ‖(jacobiSym ((n * r : ℕ) : ℤ) q : ℂ)‖ * ‖∑ ab, F ab‖ * _ ≤ _
  calc
    _ ≤ Real.sqrt q * 1 * (q.divisors.card : ℝ) * r :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hJ (by positivity)) hsum (norm_nonneg _) (by positivity))
        (norm_halfWeightInverseSum_le_modulus _ _ _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The dyadic summand after the square-root normalization. -/
theorem norm_halfWeightInverseSum_diagonal_div_sqrt_le {q r n : ℕ} [NeZero q] [NeZero r]
    [NeZero (q * r)] (j : ℕ) (h : q.Coprime r) (hq : Odd q) (hr : 4 ∣ r) (hn : n.Coprime q) :
    ‖halfWeightInverseSum j (q * r) n n‖ / Real.sqrt ((q * r : ℕ) : ℝ) ≤
      (q.divisors.card : ℝ) * Real.sqrt r := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast NeZero.pos r
  rw [Nat.cast_mul, Real.sqrt_mul hqpos.le]
  apply (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hqpos) (Real.sqrt_pos.mpr hrpos))).mpr
  refine (norm_halfWeightInverseSum_diagonal_le j h hq hr hn).trans_eq ?_
  have hsq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hrpos.le
  calc
    _ = Real.sqrt q * (q.divisors.card : ℝ) * (Real.sqrt r * Real.sqrt r) := by rw [hsq]
    _ = _ := by ring

#print axioms norm_halfWeightInverseSum_diagonal_div_sqrt_le

end Erdos1107Research
