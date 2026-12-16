import OddSalieSum
import SalieSum
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace Erdos1107Research

open scoped BigOperators Real

/-- A standard quadratic Gauss sum in an odd modulus. -/
noncomputable abbrev standardGauss (q a : ℕ) [NeZero q] : ℂ :=
  quadraticGauss (ZMod.stdAddChar (N := q)) (a : ZMod q)

private theorem standardGauss_congr (a : ℕ) {q r : ℕ} [NeZero q] [NeZero r] (h : q = r) :
    standardGauss q a = standardGauss r a := by
  subst r
  rfl

private theorem standardGauss_one_modulus (a : ℕ) : standardGauss 1 a = standardGauss 1 1 := by
  have h : ((a : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  change quadraticGauss ZMod.stdAddChar ((a : ℕ) : ZMod 1) =
    quadraticGauss ZMod.stdAddChar (1 : ZMod 1)
  rw [h]

private theorem standardGauss_prime_scaling {p a : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (ha : a.Coprime p) : standardGauss p a = (jacobiSym a p : ℂ) * standardGauss p 1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
  have ha₀ : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr ha).ne_zero
  have h := sum_squares_mul_quadraticChar ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar p) hF ha₀
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simpa only [quadraticGauss, legendreSym, Int.cast_natCast, Nat.cast_one, one_mul] using h

theorem standardGauss_prime_pow_scaling {p a : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (ha : a.Coprime p) (e : ℕ) :
    standardGauss (p ^ e) a = (jacobiSym a (p ^ e) : ℂ) * standardGauss (p ^ e) 1 := by
  have h2 : Nat.Coprime 2 p := (Fact.out : p.Prime).odd_of_ne_two hp |>.coprime_two_left
  have ha₀ : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime a p).mpr ha).ne_zero
  have hsq : jacobiSym (a : ℤ) p ^ 2 = 1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact legendreSym.sq_one p (a := (a : ℤ)) (by simpa only [Int.cast_natCast] using ha₀)
  induction e using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, jacobiSym.one_right, Int.cast_one, one_mul] using standardGauss_one_modulus a
  | one => simpa only [pow_one] using standardGauss_prime_scaling hp ha
  | more k ih _ =>
    have hpow : p ^ (k + 2) = p * (p * p ^ k) := by rw [pow_succ', pow_succ']
    have h2' : Nat.Coprime 2 (p * (p * p ^ k)) := h2.mul_right (h2.mul_right (h2.pow_right k))
    have ha' : Nat.Coprime a (p * (p * p ^ k)) := ha.mul_right (ha.mul_right (ha.pow_right k))
    have hjac : jacobiSym (a : ℤ) (p ^ (k + 2)) = jacobiSym a (p ^ k) := by
      rw [jacobiSym.pow_right, jacobiSym.pow_right, pow_add, hsq, mul_one]
    rw [hjac, standardGauss_congr a hpow, standardGauss_congr 1 hpow]
    rw [show standardGauss (p * (p * p ^ k)) a = (p : ℂ) * standardGauss (p ^ k) a from
        std_quadraticGauss_descend p (p ^ k) a h2' ha',
      show standardGauss (p * (p * p ^ k)) 1 = (p : ℂ) * standardGauss (p ^ k) 1 from
        std_quadraticGauss_descend p (p ^ k) 1 h2' (Nat.coprime_one_left _), ih]
    ring

private theorem stdAddChar_nat {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = Complex.exp (2 * π * Complex.I * n / q) := by
  rw [← Int.cast_natCast n, ZMod.stdAddChar_coe, Int.cast_natCast]

theorem stdAddChar_crt_nat {q m : ℕ} [NeZero q] [NeZero m] [NeZero (q * m)]
    (x y : ℕ) :
    ZMod.stdAddChar (↑(m * x + q * y : ℕ) : ZMod (q * m)) =
      ZMod.stdAddChar (x : ZMod q) * ZMod.stdAddChar (y : ZMod m) := by
  rw [stdAddChar_nat, stdAddChar_nat, stdAddChar_nat, ← Complex.exp_add]
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  push_cast
  field_simp

/-- Chinese remainder decomposition of the homogeneous Gauss sum with the
standard additive character. -/
theorem standardGauss_crt {q m : ℕ} [NeZero q] [NeZero m] [NeZero (q * m)]
    (hqm : q.Coprime m) (a : ℕ) :
    standardGauss (q * m) a = standardGauss q (a * m) * standardGauss m (a * q) := by
  let e := ZMod.chineseRemainder hqm
  let φ (x : ZMod q × ZMod m) : ZMod (q * m) := ↑(m * x.1.val + q * x.2.val : ℕ)
  have he (x : ZMod q × ZMod m) : e (φ x) = (m * x.1, q * x.2) := by
    change e (↑(m * x.1.val + q * x.2.val : ℕ) : ZMod (q * m)) = _
    rw [map_natCast]
    apply Prod.ext
    · change (↑(m * x.1.val + q * x.2.val : ℕ) : ZMod q) = m * x.1
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, add_zero]
    · change (↑(m * x.1.val + q * x.2.val : ℕ) : ZMod m) = q * x.2
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul, zero_add]
  have hbij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩
    intro x y hxy
    have hxy' := congrArg e hxy
    rw [he, he, Prod.mk.injEq] at hxy'
    exact Prod.ext (((ZMod.isUnit_iff_coprime m q).mpr hqm.symm).mul_right_inj.mp hxy'.1)
      (((ZMod.isUnit_iff_coprime q m).mpr hqm).mul_right_inj.mp hxy'.2)
  have hterm (x : ZMod q × ZMod m) :
      ZMod.stdAddChar ((a : ZMod (q * m)) * (φ x) ^ 2) =
        ZMod.stdAddChar ((↑(a * m : ℕ) : ZMod q) * x.1 ^ 2) *
          ZMod.stdAddChar ((↑(a * q : ℕ) : ZMod m) * x.2 ^ 2) := by
    have hzero : (q : ZMod (q * m)) * (m : ZMod (q * m)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    have heq : (a : ZMod (q * m)) * (φ x) ^ 2 =
        ↑(m * (a * m * x.1.val ^ 2) + q * (a * q * x.2.val ^ 2) : ℕ) := by
      dsimp [φ]
      push_cast
      linear_combination 2 * (a : ZMod (q * m)) * x.1.val * x.2.val * hzero
    rw [heq, stdAddChar_crt_nat]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold standardGauss quadraticGauss
  calc
    _ = ∑ x : ZMod q × ZMod m, ZMod.stdAddChar ((a : ZMod (q * m)) * (φ x) ^ 2) :=
      (Fintype.sum_bijective φ hbij _ _ (fun _ => rfl)).symm
    _ = _ := by
      simp_rw [hterm]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private theorem standardGauss_scaling_aux (q : ℕ) :
    ∀ [NeZero q], Odd q → ∀ a : ℕ, a.Coprime q →
      standardGauss q a = (jacobiSym a q : ℂ) * standardGauss q 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero =>
    rintro ⟨h⟩
    exact (h rfl).elim
  | prime_pow p k hp =>
    intro _ hodd a ha
    cases k with
    | zero => simpa only [pow_zero, jacobiSym.one_right, Int.cast_one, one_mul] using standardGauss_one_modulus a
    | succ k =>
      have : Fact p.Prime := ⟨hp⟩
      have hp₂ : p ≠ 2 := by
        intro h
        subst p
        exact (by decide : ¬ Nat.Coprime 2 2)
          (hodd.coprime_two_left.coprime_dvd_right (dvd_pow_self 2 k.succ_ne_zero))
      exact standardGauss_prime_pow_scaling hp₂ (ha.coprime_dvd_right (dvd_pow_self p k.succ_ne_zero)) (k + 1)
  | coprime q m hq hm hqm ihq ihm =>
    intro _ hodd a ha
    have : NeZero q := ⟨by omega⟩
    have : NeZero m := ⟨by omega⟩
    have hqodd : Odd q := (Nat.odd_mul.mp hodd).1
    have hmodd : Odd m := (Nat.odd_mul.mp hodd).2
    have haq : a.Coprime q := ha.coprime_dvd_right (dvd_mul_right q m)
    have ham : a.Coprime m := ha.coprime_dvd_right (dvd_mul_left m q)
    have hscaleq : standardGauss q (a * m) = (jacobiSym a q : ℂ) * standardGauss q m := by
      rw [ihq hqodd (a * m) (haq.mul_left hqm.symm), ihq hqodd m hqm.symm]
      rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      ring
    have hscalem : standardGauss m (a * q) = (jacobiSym a m : ℂ) * standardGauss m q := by
      rw [ihm hmodd (a * q) (ham.mul_left hqm), ihm hmodd q hqm]
      rw [Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
      ring
    rw [standardGauss_crt hqm a, standardGauss_crt hqm 1, hscaleq, hscalem,
      jacobiSym.mul_right, Int.cast_mul, one_mul, one_mul]
    ring

/-- Gauss scaling in every odd modulus, with the Jacobi symbol. -/
theorem standardGauss_scaling (q : ℕ) [NeZero q] (hodd : Odd q) (a : ℕ) (ha : a.Coprime q) :
    standardGauss q a = (jacobiSym a q : ℂ) * standardGauss q 1 :=
  standardGauss_scaling_aux q hodd a ha

#print axioms standardGauss_scaling

private lemma jacobi_eq_of_cast_eq {q : ℕ} {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) :
    jacobiSym a q = jacobiSym b q := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff a b q).mp h)

/-- The Jacobi symbol evaluated on the units of the residue ring. -/
def jacobiUnit (q : ℕ) [NeZero q] : (ZMod q)ˣ →* ℂ where
  toFun x := jacobiSym (x : ZMod q).val q
  map_one' := by
    change (jacobiSym ((1 : ZMod q).val : ℤ) q : ℂ) = 1
    have h := jacobi_eq_of_cast_eq (q := q)
      (a := ((1 : ZMod q).val : ℤ)) (b := 1) (by simp)
    rw [h, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    change (jacobiSym (((x * y : (ZMod q)ˣ) : ZMod q).val : ℤ) q : ℂ) =
      (jacobiSym ((x : ZMod q).val : ℤ) q : ℂ) * (jacobiSym ((y : ZMod q).val : ℤ) q : ℂ)
    have h := jacobi_eq_of_cast_eq (q := q)
      (a := (((x * y : (ZMod q)ˣ) : ZMod q).val : ℤ))
      (b := ((x : ZMod q).val : ℤ) * ((y : ZMod q).val : ℤ)) (by
        push_cast
        simp only [ZMod.natCast_zmod_val])
    rw [h, jacobiSym.mul_left, Int.cast_mul]

/-- Salié sums with the standard additive character and the Jacobi twist. -/
noncomputable def salieStandard (q : ℕ) [NeZero q] (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, jacobiUnit q x * ZMod.stdAddChar (a * (x : ZMod q) + b * (↑x⁻¹ : ZMod q))

/-- The complete Salié evaluation in every odd modulus with a unit second
parameter. -/
theorem salieStandard_eval (q : ℕ) [NeZero q] (hodd : Odd q) (a : ZMod q) (b : (ZMod q)ˣ) :
    salieStandard q a (b : ZMod q) =
      quadraticGauss (ZMod.stdAddChar (N := q)) (b : ZMod q) *
      ∑ y : ZMod q, if y ^ 2 = 4 * a * (b : ZMod q) then ZMod.stdAddChar y else 0 := by
  let two := ZMod.unitOfCoprime 2 hodd.coprime_two_left
  have hscale (u : (ZMod q)ˣ) :
      quadraticGauss (ZMod.stdAddChar (N := q)) (u : ZMod q) =
        jacobiUnit q u * quadraticGauss (ZMod.stdAddChar (N := q)) 1 := by
    have ha : (u : ZMod q).val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by
      rw [ZMod.natCast_zmod_val]; exact u.isUnit)
    have h := standardGauss_scaling q hodd (u : ZMod q).val ha
    simpa only [standardGauss, Nat.cast_one, ZMod.natCast_zmod_val, jacobiUnit,
      MonoidHom.coe_mk, OneHom.coe_mk] using h
  exact salie_sum_of_gauss_scaling ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q)
    two b (ZMod.coe_unitOfCoprime 2 hodd.coprime_two_left) a (jacobiUnit q) hscale

#print axioms salieStandard_eval

end Erdos1107Research
