import Mathlib.NumberTheory.GaussSum
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

namespace Erdos1107Research

open scoped BigOperators

section FiniteRing

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- The homogeneous quadratic Gauss sum, including imprimitive quadratic twists. -/
def quadraticGauss (ψ : AddChar R ℂ) (a : R) : ℂ := ∑ x : R, ψ (a * x ^ 2)

omit [DecidableEq R] in
private theorem sum_quadratic_nonunit (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    {c : R} (hc : ¬ IsUnit c) : ∑ x : R, ψ (c * x ^ 2 + x) = 0 := by
  have hnot : ¬ Function.Injective (fun x : R => c * x) := by
    intro hinj
    obtain ⟨d, hd⟩ := Finite.surjective_of_injective hinj 1
    exact hc (isUnit_iff_exists_inv.mpr ⟨d, hd⟩)
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨x, y, hxy, hne⟩ := hnot
  let w := x - y
  have hw : w ≠ 0 := sub_ne_zero.mpr hne
  have hcw : c * w = 0 := by dsimp [w]; rw [mul_sub, hxy, sub_self]
  have hneChar : ∃ d : R, ψ (d * w) ≠ 1 := by
    by_contra h
    push Not at h
    apply hψ hw
    ext d
    simpa [AddChar.mulShift_apply, mul_comm] using h d
  obtain ⟨d, hd⟩ := hneChar
  let s := d * w
  have hcs : c * s = 0 := by dsimp [s]; rw [mul_left_comm, hcw, mul_zero]
  let A := ∑ x : R, ψ (c * x ^ 2 + x)
  have hshift : A = ψ s * A := by
    calc
      A = ∑ z : R, ψ (c * (z + s) ^ 2 + (z + s)) :=
        (Equiv.sum_comp (Equiv.addRight s) (fun z => ψ (c * z ^ 2 + z))).symm
      _ = ψ s * A := by
        rw [show ψ s * A = _ from Finset.mul_sum _ _ _]
        apply Finset.sum_congr rfl
        intro z _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        linear_combination (2 * z + s) * hcs
  by_contra hA
  change A ≠ 0 at hA
  apply hd
  change ψ s = 1
  apply mul_right_cancel₀ hA
  rw [one_mul, ← hshift]

omit [DecidableEq R] in
private theorem sum_quadratic_unit (ψ : AddChar R ℂ) (two c : Rˣ) (h2 : (two : R) = 2) :
    ∑ x : R, ψ ((c : R) * x ^ 2 + x) =
      ψ (↑((-(two ^ 2 * c))⁻¹) : R) * quadraticGauss ψ c := by
  let d := (two * c)⁻¹
  have hd : (2 : R) * c * d = 1 := by
    rw [← h2, ← Units.val_mul, Units.mul_inv]
  have hneg : -(c * d ^ 2) = (-(two ^ 2 * c))⁻¹ := by
    change -(c * (two * c)⁻¹ ^ 2) = _
    rw [← neg_one_mul, ← neg_one_mul (two ^ 2 * c)]
    have hsign : (-1 : Rˣ)⁻¹ = -1 := by
      apply inv_eq_of_mul_eq_one_left
      simp
    simp only [mul_inv_rev, hsign, mul_pow]
    calc
      _ = (c * c⁻¹) * (c⁻¹ * (two⁻¹ ^ 2 * -1)) := by rw [pow_two (c⁻¹)]; ac_rfl
      _ = _ := by simp [inv_pow]
  calc
    ∑ x : R, ψ ((c : R) * x ^ 2 + x) =
        ∑ x : R, ψ (↑((-(two ^ 2 * c))⁻¹) : R) * ψ ((c : R) * (x + (d : R)) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul, ← hneg]
      push_cast
      congr 1
      linear_combination -x * hd
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.addRight (d : R)) (fun x => ψ ((c : R) * x ^ 2))

private theorem quadraticGauss_mul_neg (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (two b : Rˣ) (h2 : (two : R) = 2) :
    quadraticGauss ψ b * quadraticGauss ψ (-((b : R))) = (Fintype.card R : ℂ) := by
  classical
  have htranslate (y : R) :
      ∑ x : R, ψ ((b : R) * x ^ 2) = ∑ x : R, ψ ((b : R) * (x + y) ^ 2) :=
    (Equiv.sum_comp (Equiv.addRight y) (fun x => ψ ((b : R) * x ^ 2))).symm
  calc
    quadraticGauss ψ b * quadraticGauss ψ (-((b : R))) =
        ∑ y : R, ∑ x : R, ψ ((b : R) * (x + y) ^ 2 - (b : R) * y ^ 2) := by
      simp only [quadraticGauss, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [htranslate y, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = ∑ x : R, ψ ((b : R) * x ^ 2) * ∑ y : R, ψ (y * (((two * b : Rˣ) : R) * x)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← AddChar.map_add_eq_mul, Units.val_mul, h2]
      congr 1
      ring
    _ = _ := by
      simp only [AddChar.sum_mulShift _ hψ]
      calc
        _ = ∑ x : R, if x = 0 then (Fintype.card R : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = 0
          · simp [hx]
          · have he : (↑(two * b) : R) * x ≠ 0 :=
              fun hh => hx ((Units.mul_right_eq_zero (two * b)).mp hh)
            simp only [Units.val_mul] at he
            simp [hx, he]
        _ = _ := by simp

private noncomputable def unitsAsSubtype : Rˣ ≃ {x : R // IsUnit x} where
  toFun u := ⟨u, u.isUnit⟩
  invFun x := x.property.unit
  left_inv u := Units.ext u.isUnit.unit_spec
  right_inv x := Subtype.ext x.property.unit_spec

/-- The square-root formula over a finite ring in terms of its quadratic Gauss sums.
For an odd residue ring the remaining change to the Jacobi twist is exactly
the scaling law for the homogeneous Gauss sum under multiplication by units. -/
theorem salie_weighted_root (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (two b : Rˣ) (h2 : (two : R) = 2) (a : R) :
    (∑ x : Rˣ, quadraticGauss ψ (↑((-(two ^ 2 * b))⁻¹ * x) : R) *
      ψ (a * (x : R) + (↑(b * x⁻¹) : R))) =
      (Fintype.card R : ℂ) * ∑ y : R, if y ^ 2 = 4 * a * (b : R) then ψ y else 0 := by
  classical
  let B : R := 4 * a * (b : R)
  let f (t : R) := ψ (-(B * t)) * (∑ y : R, ψ (t * y ^ 2 + y))
  have hf (t : R) (hu : ¬ IsUnit t) : f t = 0 := by
    simp [f, sum_quadratic_nonunit ψ hψ hu]
  have hroot : (Fintype.card R : ℂ) * (∑ y : R, if y ^ 2 = B then ψ y else 0) =
      ∑ t : R, f t := by
    calc
      (Fintype.card R : ℂ) * (∑ y : R, if y ^ 2 = B then ψ y else 0) =
          ∑ y : R, (∑ t : R, ψ (t * (y ^ 2 - B))) * ψ y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.sum_mulShift _ hψ]
        simp only [sub_eq_zero]
        split_ifs <;> simp
      _ = _ := by
        dsimp [f]
        simp only [Finset.sum_mul, Finset.mul_sum, ← AddChar.map_add_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        ring
  let c := -(two ^ 2 * b)
  let W (x : Rˣ) := quadraticGauss ψ (↑(c⁻¹ * x) : R) *
    ψ (a * (x : R) + (↑(b * x⁻¹) : R))
  change (∑ x : Rˣ, W x) = (Fintype.card R : ℂ) * ∑ y : R, if y ^ 2 = B then ψ y else 0
  rw [hroot, ← Equiv.sum_comp (Equiv.mulLeft c) W]
  have hphase (t : Rˣ) : b * (c * t)⁻¹ = (-(two ^ 2 * t))⁻¹ := by
    have hc : c = -(two ^ 2) * b := by dsimp [c]; rw [neg_mul]
    rw [hc, ← neg_mul (two ^ 2) t]
    simp only [mul_inv_rev]
    calc
      _ = (b * b⁻¹) * (t⁻¹ * (-(two ^ 2))⁻¹) := by ac_rfl
      _ = _ := by simp
  have hphase' (t : Rˣ) : a * (↑(c * t) : R) = -(B * (t : R)) := by
    simp only [B, c, pow_two, Units.val_mul, Units.val_neg, h2]
    ring
  calc
    ∑ t : Rˣ, W (Equiv.mulLeft c t) = ∑ t : Rˣ, f t := by
      apply Finset.sum_congr rfl
      intro t _
      change W (c * t) = f t
      dsimp only [W]
      rw [inv_mul_cancel_left, hphase, hphase']
      rw [AddChar.map_add_eq_mul]
      change _ = ψ (-(B * (t : R))) * (∑ y : R, ψ ((t : R) * y ^ 2 + y))
      rw [sum_quadratic_unit ψ two t h2]
      ring
    _ = ∑ t : {x : R // IsUnit x}, f t :=
      Equiv.sum_comp (unitsAsSubtype (R := R)) (fun t => f t)
    _ = ∑ t ∈ Finset.univ.filter IsUnit, f t :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ t : R, f t := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs with ht
      · rfl
      · exact (hf t ht).symm

#print axioms salie_weighted_root

omit [DecidableEq R] in
private theorem quadraticGauss_square_mul (ψ : AddChar R ℂ) (c : R) (u : Rˣ) :
    quadraticGauss ψ (c * (u : R) ^ 2) = quadraticGauss ψ c := by
  unfold quadraticGauss
  have h := Equiv.sum_comp u.mulLeft (fun x : R => ψ (c * x ^ 2))
  simp only [Units.mulLeft_apply, mul_pow, ← mul_assoc] at h
  simpa only [← mul_assoc] using h

/-- Once the unit-scaling law for the homogeneous Gauss sum is supplied,
the Salié twist evaluates to the square-root sum with prefactor `quadraticGauss ψ b`. -/
theorem salie_sum_of_gauss_scaling (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (two b : Rˣ) (h2 : (two : R) = 2) (a : R) (χ : Rˣ →* ℂ)
    (hscale : ∀ u : Rˣ, quadraticGauss ψ (u : R) = χ u * quadraticGauss ψ 1) :
    (∑ x : Rˣ, χ x * ψ (a * (x : R) + (↑(b * x⁻¹) : R))) =
      quadraticGauss ψ (b : R) * ∑ y : R, if y ^ 2 = 4 * a * (b : R) then ψ y else 0 := by
  let H := quadraticGauss ψ
  let c := -(two ^ 2 * b)
  let S := ∑ x : Rˣ, χ x * ψ (a * (x : R) + (↑(b * x⁻¹) : R))
  let T := ∑ y : R, if y ^ 2 = 4 * a * (b : R) then ψ y else 0
  have hs (x : Rˣ) : H (↑(c⁻¹ * x) : R) = H (↑c⁻¹ : R) * χ x := by
    change quadraticGauss ψ (↑(c⁻¹ * x) : R) = quadraticGauss ψ (↑c⁻¹ : R) * χ x
    rw [hscale (c⁻¹ * x), hscale c⁻¹, map_mul]
    ring
  have hsum := salie_weighted_root ψ hψ two b h2 a
  change (∑ x : Rˣ, H (↑(c⁻¹ * x) : R) * ψ (a * (x : R) + (↑(b * x⁻¹) : R))) =
    (Fintype.card R : ℂ) * T at hsum
  simp_rw [hs, mul_assoc, ← Finset.mul_sum] at hsum
  change H (↑c⁻¹ : R) * S = _ at hsum
  have hcinv : H (↑c⁻¹ : R) = H (c : R) := by
    calc
      _ = H ((c : R) * (↑c⁻¹ : R) ^ 2) := by
        rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
      _ = _ := quadraticGauss_square_mul ψ c c⁻¹
  have hc : H (c : R) = H (-(b : R)) := by
    have hbase : (c : R) = -(b : R) * (two : R) ^ 2 := by
      simp only [c, Units.val_neg, Units.val_mul, pow_two]
      ring
    rw [hbase]
    exact quadraticGauss_square_mul ψ (-(b : R)) two
  have hprod : H (b : R) * H (↑c⁻¹ : R) = (Fintype.card R : ℂ) := by
    rw [hcinv, hc]
    exact quadraticGauss_mul_neg ψ hψ two b h2
  change S = H b * T
  have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card R ≠ 0)
  apply mul_left_cancel₀ hn
  calc
    (Fintype.card R : ℂ) * S = (H (b : R) * H (↑c⁻¹ : R)) * S := by rw [hprod]
    _ = H (b : R) * ((Fintype.card R : ℂ) * T) := by rw [mul_assoc, hsum]
    _ = (Fintype.card R : ℂ) * (H (b : R) * T) := by ring

#print axioms salie_sum_of_gauss_scaling

/-- Averaging translations by a square-zero element restricts the homogeneous
quadratic Gauss sum to the elements annihilated by it. For a prime-power modulus
the choice `d = p ^ (k + 1)` gives the descent from `p ^ (k + 2)` to `p ^ k`. -/
theorem quadraticGauss_annihilator (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (two c : Rˣ) (h2 : (two : R) = 2) (d : R) (hd : d ^ 2 = 0) :
    quadraticGauss ψ (c : R) = ∑ x : R, if d * x = 0 then ψ ((c : R) * x ^ 2) else 0 := by
  let f (x : R) := ψ ((c : R) * x ^ 2)
  have hn : (Fintype.card R : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card R ≠ 0)
  apply mul_left_cancel₀ hn
  calc
    (Fintype.card R : ℂ) * quadraticGauss ψ (c : R) = ∑ y : R, ∑ x : R, f (x + d * y) := by
      have hshift (y : R) : (∑ x, f (x + d * y)) = ∑ x, f x :=
        Equiv.sum_comp (Equiv.addRight (d * y)) f
      simp_rw [hshift]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, quadraticGauss, f]
    _ = ∑ x : R, f x * ∑ y : R, ψ (y * ((↑(two * c) : R) * (d * x))) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [show f x = ψ ((c : R) * x ^ 2) from rfl, ← AddChar.map_add_eq_mul]
      dsimp [f]
      rw [h2]
      congr 1
      linear_combination (c : R) * y ^ 2 * hd
    _ = (Fintype.card R : ℂ) * ∑ x : R, if d * x = 0 then ψ ((c : R) * x ^ 2) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [AddChar.sum_mulShift _ hψ]
      have he : (↑(two * c) : R) * (d * x) = 0 ↔ d * x = 0 := Units.mul_right_eq_zero _
      simp only [he]
      split_ifs <;> simp [f, mul_comm]

#print axioms quadraticGauss_annihilator

end FiniteRing

set_option maxHeartbeats 1000000 in
open ZMod in
/-- The standard quadratic Gauss sum descends by two powers of an odd prime.
The same argument applies whenever the larger odd modulus is `p * (p * m)`. -/
theorem std_quadraticGauss_descend (p m a : ℕ) [NeZero p] [NeZero m]
    [NeZero (p * (p * m))] (htwo : Nat.Coprime 2 (p * (p * m)))
    (ha : Nat.Coprime a (p * (p * m))) :
    quadraticGauss (stdAddChar (N := p * (p * m))) a =
      (p : ℂ) * quadraticGauss (stdAddChar (N := m)) a := by
  classical
  let d := p * m
  let n := p * d
  let ψ := stdAddChar (N := n)
  have hp : 0 < p := NeZero.pos p
  have hdpos : 0 < d := Nat.mul_pos hp (NeZero.pos m)
  let two : (ZMod n)ˣ := (unitOfCoprime 2 htwo)
  let c : (ZMod n)ˣ := (unitOfCoprime a ha)
  have h2 : (two : ZMod n) = 2 := coe_unitOfCoprime 2 htwo
  have hc : (c : ZMod n) = a := coe_unitOfCoprime a ha
  have hd : (d : ZMod n) ^ 2 = 0 := by
    rw [← Nat.cast_pow, natCast_eq_zero_iff]
    exact ⟨m, by dsimp [n, d]; ring⟩
  have hdiv (x : ZMod n) : (d : ZMod n) * x = 0 ↔ p ∣ x.val := by
    conv_lhs => rw [← natCast_zmod_val x, ← Nat.cast_mul, natCast_eq_zero_iff]
    change p * d ∣ d * x.val ↔ _
    rw [mul_comm p d, Nat.mul_dvd_mul_iff_left hdpos]
  let e : Fin d ≃ {x : ZMod n // (d : ZMod n) * x = 0} := {
    toFun w := ⟨((p * w.val : ℕ) : ZMod n), (hdiv _).mpr (by
      rw [val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left w.isLt hp)]
      exact Nat.dvd_mul_right p _)⟩
    invFun x := ⟨x.val.val / p, (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [mul_comm d p]
      exact val_lt x.val)⟩
    left_inv w := by
      apply Fin.ext
      change (((p * w.val : ℕ) : ZMod n).val / p) = w.val
      rw [val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left w.isLt hp), Nat.mul_div_cancel_left _ hp]
    right_inv x := by
      apply Subtype.ext
      change ((p * (x.val.val / p) : ℕ) : ZMod n) = x.val
      rw [Nat.mul_div_cancel' ((hdiv x.val).mp x.property), natCast_zmod_val]
  }
  have hscaled (w : ℕ) :
      ψ ((a : ZMod n) * (↑(p * w : ℕ) : ZMod n) ^ 2) =
        stdAddChar (N := m) ((a : ZMod m) * (w : ZMod m) ^ 2) := by
    change stdAddChar (N := n) ((a : ZMod n) * (↑(p * w : ℕ) : ZMod n) ^ 2) = _
    rw [show ((a : ZMod n) * (↑(p * w : ℕ) : ZMod n) ^ 2) =
        (((a : ℤ) * ((p : ℤ) * w) ^ 2 : ℤ) : ZMod n) by push_cast; rfl,
      show ((a : ZMod m) * (w : ZMod m) ^ 2) =
        (((a : ℤ) * (w : ℤ) ^ 2 : ℤ) : ZMod m) by push_cast; rfl,
      stdAddChar_coe, stdAddChar_coe]
    congr 1
    push_cast
    simp only [n, d, Nat.cast_mul]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
    field_simp
  change quadraticGauss ψ (a : ZMod n) = _
  rw [← hc, quadraticGauss_annihilator ψ (isPrimitive_stdAddChar n) two c h2 d hd, hc,
    ← Finset.sum_filter]
  have hfilt (x : ZMod n) :
      x ∈ Finset.univ.filter (fun y : ZMod n => (d : ZMod n) * y = 0) ↔ (d : ZMod n) * x = 0 := by simp
  rw [Finset.sum_subtype _ hfilt, ← Equiv.sum_comp e]
  change (∑ w : Fin d, ψ ((a : ZMod n) * (↑(p * w.val : ℕ) : ZMod n) ^ 2)) = _
  let f (x : ZMod m) := stdAddChar ((a : ZMod m) * x ^ 2)
  have hcast (w : Fin p × Fin m) : ((finProdFinEquiv w).val : ZMod m) = (w.2.val : ZMod m) := by
    change (↑(w.2.val + m * w.1.val : ℕ) : ZMod m) = _
    simp only [Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, add_zero]
  have hbij : Function.Bijective (fun j : Fin m => ((j : ℕ) : ZMod m)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j hij => ?_, by simp⟩
    have hval := congrArg ZMod.val hij
    exact Fin.ext (by simpa only [val_natCast_of_lt i.isLt, val_natCast_of_lt j.isLt] using hval)
  have hfin : (∑ w : Fin m, f (w.val : ZMod m)) = quadraticGauss stdAddChar (a : ZMod m) :=
    Fintype.sum_bijective _ hbij _ _ fun _ => rfl
  calc
    (∑ w : Fin d, ψ ((a : ZMod n) * (↑(p * w.val : ℕ) : ZMod n) ^ 2)) =
        ∑ w : Fin d, f (w.val : ZMod m) := Finset.sum_congr rfl fun w _ => hscaled w.val
    _ = ∑ w : Fin p × Fin m, f ((finProdFinEquiv w).val : ZMod m) :=
      (Equiv.sum_comp (@finProdFinEquiv p m) (fun w : Fin d => f (w.val : ZMod m))).symm
    _ = ∑ w : Fin p × Fin m, f (w.2.val : ZMod m) :=
      Finset.sum_congr rfl fun w _ => congrArg f (hcast w)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin p, ∑ w : Fin m, f (w.val : ZMod m)) = _
      rw [hfin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

#print axioms std_quadraticGauss_descend

end Erdos1107Research
