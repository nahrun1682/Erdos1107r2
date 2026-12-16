import PrimeCorrelationCompletion

namespace Erdos1107Research

private theorem castHom_eq_nat_val {m q : ℕ} [NeZero q] (h : m ∣ q) (x : ZMod q) :
    ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
  change (ZMod.cast x : ZMod m) = _
  exact ZMod.cast_eq_val x

/-- When the original coefficient is a unit modulo b, the common divisor of
the new frequency and b divides the difference of the two dilations. -/
theorem inverseCorrelationFrequency_gcd_dvd_difference {b r P₁ P₂ : ℕ}
    [NeZero b] [NeZero (b * r)]
    (c : ZMod (b * r)) (p₁ p₂ : (ZMod (b * r))ˣ)
    (hp₁ : (p₁ : ZMod (b * r)) = (P₁ : ZMod (b * r)))
    (hp₂ : (p₂ : ZMod (b * r)) = (P₂ : ZMod (b * r))) (hP : P₁ ≤ P₂)
    (hc : IsUnit (ZMod.castHom (dvd_mul_right b r) (ZMod b) c)) :
    (inverseCorrelationFrequency c p₁ p₂).val.gcd b ∣ P₂ - P₁ := by
  let d := inverseCorrelationFrequency c p₁ p₂
  let g := d.val.gcd b
  let f := ZMod.castHom (dvd_mul_right b r) (ZMod b)
  let e := ZMod.castHom (Nat.gcd_dvd_right d.val b) (ZMod g)
  let F := e.comp f
  have hzero : e (f d) = 0 := by
    rw [show f d = (d.val : ZMod b) from castHom_eq_nat_val _ _, map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.gcd_dvd_left _ _
  change F d = 0 at hzero
  have hcu : IsUnit (F c) := hc.map e
  have hpu : IsUnit (F (↑(p₁ * p₂)⁻¹ : ZMod (b * r))) := ((p₁ * p₂)⁻¹).isUnit.map F
  change F (inverseCorrelationFrequency c p₁ p₂) = 0 at hzero
  simp only [inverseCorrelationFrequency, map_mul, map_sub, hp₁, hp₂, map_natCast] at hzero
  rw [hpu.mul_left_eq_zero, hcu.mul_right_eq_zero, ← Nat.cast_sub hP, ZMod.natCast_eq_zero_iff] at hzero
  exact hzero

/-- Control the common divisor at the full modulus by the residual factor
and the difference of the two dilations. -/
theorem inverseCorrelationFrequency_gcd_le {b r P₁ P₂ : ℕ}
    [NeZero b] [NeZero (b * r)]
    (c : ZMod (b * r)) (p₁ p₂ : (ZMod (b * r))ˣ)
    (hp₁ : (p₁ : ZMod (b * r)) = (P₁ : ZMod (b * r)))
    (hp₂ : (p₂ : ZMod (b * r)) = (P₂ : ZMod (b * r))) (hP : P₁ < P₂)
    (hc : IsUnit (ZMod.castHom (dvd_mul_right b r) (ZMod b) c)) :
    (inverseCorrelationFrequency c p₁ p₂).val.gcd (b * r) ≤ r * (P₂ - P₁) := by
  let d := inverseCorrelationFrequency c p₁ p₂
  have hg : d.val.gcd b ∣ P₂ - P₁ :=
    inverseCorrelationFrequency_gcd_dvd_difference c p₁ p₂ hp₁ hp₂ hP.le hc
  have hle : d.val.gcd (b * r) ∣ d.val.gcd b * r := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _)
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (b * r)))
  calc
    _ ≤ d.val.gcd b * r := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (NeZero.pos b)) hr) hle
    _ ≤ (P₂ - P₁) * r := Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.sub_pos_of_lt hP) hg)
    _ = _ := mul_comm _ _

/-- The first completion after factor-pair reciprocity has a unit coefficient
modulo the odd factor b, so its gcd is controlled by the two prime indices. -/
theorem bilinearCorrelationFrequency_gcd_le {b r P₁ P₂ n : ℕ}
    [NeZero b] [NeZero (b * r)]
    (hbr : b.Coprime r) (hn : (4 * n).Coprime b) (s : ZMod r) (p₁ p₂ : (ZMod (b * r))ˣ)
    (hp₁ : (p₁ : ZMod (b * r)) = (P₁ : ZMod (b * r)))
    (hp₂ : (p₂ : ZMod (b * r)) = (P₂ : ZMod (b * r))) (hP : P₁ < P₂) :
    (inverseCorrelationFrequency ((2 * (n : ZMod (b * r))) * bilinearPhaseCoefficient hbr s)
      p₁ p₂).val.gcd (b * r) ≤ r * (P₂ - P₁) := by
  apply inverseCorrelationFrequency_gcd_le _ p₁ p₂ hp₁ hp₂ hP
  let f := ZMod.castHom (dvd_mul_right b r) (ZMod b)
  let e := ZMod.chineseRemainder hbr
  have hf (x : ZMod (b * r)) : f x = (e x).1 := by
    have he : e x = (x.val : ZMod b × ZMod r) := by
      rw [← map_natCast e, ZMod.natCast_zmod_val]
    exact (castHom_eq_nat_val _ _).trans (congrArg Prod.fst he).symm
  have hcoeff : f (bilinearPhaseCoefficient hbr s) = -2 := by
    rw [hf]
    change (e (e.symm (-2, s - 1))).1 = _
    rw [e.apply_symm_apply]
  change IsUnit (f ((2 * (n : ZMod (b * r))) * bilinearPhaseCoefficient hbr s))
  rw [map_mul, map_mul, map_ofNat, map_natCast, hcoeff]
  have hu := (ZMod.isUnit_iff_coprime (4 * n) b).mpr hn
  convert hu.neg using 1
  push_cast
  ring

#print axioms bilinearCorrelationFrequency_gcd_le

end Erdos1107Research
