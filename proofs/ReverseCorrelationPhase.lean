import InverseSumCRT
import InverseSumCompletion

namespace Erdos1107Research

open scoped ComplexConjugate

/-- For the completion in b, the residual coefficient has components 2 and
s + 1 after shifting the phase by its constant residue at b. -/
def reversePhaseCoefficient {a r : ℕ} (h : a.Coprime r) (s : ZMod r) : ZMod (a * r) :=
  (ZMod.chineseRemainder h).symm (2, s + 1)

theorem reversePhaseCoefficient_vals {a r : ℕ} [NeZero (a * r)] (h : a.Coprime r)
    (s : ZMod r) :
    (((reversePhaseCoefficient h s).val : ZMod a), ((reversePhaseCoefficient h s).val : ZMod r)) =
      (2, s + 1) := by
  let e := ZMod.chineseRemainder h
  change ((reversePhaseCoefficient h s).val : ZMod a × ZMod r) = _
  rw [← map_natCast e, ZMod.natCast_zmod_val]
  exact e.apply_symm_apply _

private theorem mul_lift_eq {m p Q : ℕ} (hQ : m * p = Q) {x y : ℤ}
    (h : (x : ZMod m) = (y : ZMod m)) :
    (p : ZMod Q) * (x : ZMod Q) = (p : ZMod Q) * (y : ZMod Q) := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y m).mp h
  have hmul : (Q : ℤ) ∣ (p : ℤ) * y - (p : ℤ) * x := by
    refine ⟨k, ?_⟩
    rw [← mul_sub, hk, ← hQ, Nat.cast_mul]
    ring
  simpa only [Int.cast_mul, Int.cast_natCast] using
    (ZMod.intCast_eq_intCast_iff_dvd_sub ((p : ℤ) * x) ((p : ℤ) * y) Q).mpr hmul

/-- Put the two inverse phases from the completion in b over their common
modulus. The frequency is the difference of the indices times one CRT
coefficient. No disjointness of a from either index is needed. -/
theorem reverseCorrelationFrequency_lift {a r p₁ p₂ : ℕ}
    [NeZero (a * p₁ * r)] [NeZero (a * p₂ * r)]
    (h₁ : (a * p₁).Coprime r) (h₂ : (a * p₂).Coprime r) (h : (a * p₁ * p₂).Coprime r)
    (s : ZMod r) :
    let Q := a * p₁ * p₂ * r
    (p₂ : ZMod Q) * ((reversePhaseCoefficient h₁ s).val : ZMod Q) -
      (p₁ : ZMod Q) * ((reversePhaseCoefficient h₂ s).val : ZMod Q) =
      ((p₂ : ZMod Q) - (p₁ : ZMod Q)) * reversePhaseCoefficient h s := by
  let Q := a * p₁ * p₂ * r
  let x := (reversePhaseCoefficient h₁ s).val
  let y := (reversePhaseCoefficient h₂ s).val
  let e := ZMod.chineseRemainder h
  have hx : ((x : ZMod (a * p₁)), (x : ZMod r)) = (2, s + 1) := reversePhaseCoefficient_vals h₁ s
  have hy : ((y : ZMod (a * p₂)), (y : ZMod r)) = (2, s + 1) := reversePhaseCoefficient_vals h₂ s
  have hxa : (p₂ : ZMod (a * p₁ * p₂)) * (x : ZMod (a * p₁ * p₂)) =
      (p₂ : ZMod (a * p₁ * p₂)) * 2 := by
    have hx' : (((x : ℤ) : ZMod (a * p₁))) = ((2 : ℤ) : ZMod (a * p₁)) := by
      simpa only [Int.cast_natCast, Int.cast_ofNat] using congrArg Prod.fst hx
    simpa only [Int.cast_natCast, Int.cast_ofNat] using mul_lift_eq rfl hx'
  have hya : (p₁ : ZMod (a * p₁ * p₂)) * (y : ZMod (a * p₁ * p₂)) =
      (p₁ : ZMod (a * p₁ * p₂)) * 2 := by
    have hy' : (((y : ℤ) : ZMod (a * p₂))) = ((2 : ℤ) : ZMod (a * p₂)) := by
      simpa only [Int.cast_natCast, Int.cast_ofNat] using congrArg Prod.fst hy
    simpa only [Int.cast_natCast, Int.cast_ofNat] using
      (mul_lift_eq (m := a * p₂) (p := p₁) (Q := a * p₁ * p₂) (by ac_rfl) hy')
  change (p₂ : ZMod Q) * (x : ZMod Q) - (p₁ : ZMod Q) * (y : ZMod Q) = _
  apply e.injective
  rw [map_sub e, map_mul e, map_mul e, map_mul e, map_sub e, map_natCast e p₂, map_natCast e p₁,
    map_natCast e x, map_natCast e y,
    show e (reversePhaseCoefficient h s) = (2, s + 1) from e.apply_symm_apply _]
  apply Prod.ext
  · change (p₂ : ZMod (a * p₁ * p₂)) * (x : ZMod (a * p₁ * p₂)) -
      (p₁ : ZMod (a * p₁ * p₂)) * (y : ZMod (a * p₁ * p₂)) = _
    rw [hxa, hya]
    exact (sub_mul _ _ _).symm
  · change (p₂ : ZMod r) * (x : ZMod r) - (p₁ : ZMod r) * (y : ZMod r) = _
    have hxr : (x : ZMod r) = s + 1 := congrArg Prod.snd hx
    have hyr : (y : ZMod r) = s + 1 := congrArg Prod.snd hy
    rw [hxr, hyr]
    exact (sub_mul _ _ _).symm

#print axioms reverseCorrelationFrequency_lift

private theorem stdAddChar_lift_modulus {m d Q : ℕ} [NeZero m] [NeZero Q] (h : m * d = Q)
    (hd : m ∣ Q) (x : ZMod Q) :
    ZMod.stdAddChar ((d : ZMod Q) * x) = ZMod.stdAddChar (ZMod.castHom hd (ZMod m) x) := by
  subst Q
  have : NeZero d := ⟨right_ne_zero_of_mul (NeZero.ne (m * d))⟩
  change _ = ZMod.stdAddChar (ZMod.cast x : ZMod m)
  rw [ZMod.cast_eq_val]
  simpa only [mul_zero, add_zero, Nat.cast_zero, AddChar.map_zero_eq_one, mul_one,
    Nat.cast_mul, ZMod.natCast_zmod_val] using stdAddChar_crt_nat (q := m) (m := d) x.val 0

/-- The two rows in the completion in b can have different moduli. Their
correlation is exactly one inverse phase at the common modulus, with the
coprimality support included. -/
theorem reverse_inversePhase_correlation {a r p₁ p₂ : ℕ}
    [NeZero (a * p₁ * r)] [NeZero (a * p₂ * r)] [NeZero (a * p₁ * p₂ * r)]
    (h₁ : (a * p₁).Coprime r) (h₂ : (a * p₂).Coprime r) (h : (a * p₁ * p₂).Coprime r)
    (hd₁ : a * p₁ * r ∣ a * p₁ * p₂ * r) (hd₂ : a * p₂ * r ∣ a * p₁ * p₂ * r)
    (s : ZMod r) (k : ℕ) (x : ZMod (a * p₁ * p₂ * r)) :
    let Q := a * p₁ * p₂ * r
    inversePhase ((k : ZMod (a * p₁ * r)) * reversePhaseCoefficient h₁ s)
        (ZMod.castHom hd₁ (ZMod (a * p₁ * r)) x) *
      conj (inversePhase ((k : ZMod (a * p₂ * r)) * reversePhaseCoefficient h₂ s)
        (ZMod.castHom hd₂ (ZMod (a * p₂ * r)) x)) =
      inversePhase ((k : ZMod Q) * ((p₂ : ZMod Q) - (p₁ : ZMod Q)) * reversePhaseCoefficient h s) x := by
  let Q := a * p₁ * p₂ * r
  let m₁ := a * p₁ * r
  let m₂ := a * p₂ * r
  let f₁ := ZMod.castHom hd₁ (ZMod m₁)
  let f₂ := ZMod.castHom hd₂ (ZMod m₂)
  let C₁ := reversePhaseCoefficient h₁ s
  let C₂ := reversePhaseCoefficient h₂ s
  let c := (k : ZMod Q) * ((p₂ : ZMod Q) - (p₁ : ZMod Q)) * reversePhaseCoefficient h s
  change inversePhase ((k : ZMod m₁) * C₁) (f₁ x) *
    conj (inversePhase ((k : ZMod m₂) * C₂) (f₂ x)) = inversePhase c x
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    let u₁ := Units.map f₁.toMonoidHom u
    let u₂ := Units.map f₂.toMonoidHom u
    have hf₁ : f₁ (u : ZMod Q) = (u₁ : ZMod m₁) := rfl
    have hf₂ : f₂ (u : ZMod Q) = (u₂ : ZMod m₂) := rfl
    have hmul₁ : m₁ * p₂ = Q := by dsimp only [m₁, Q]; ac_rfl
    have hmul₂ : m₂ * p₁ = Q := by dsimp only [m₂, Q]; ac_rfl
    let y₁ := ((k : ZMod Q) * (C₁.val : ZMod Q)) * (↑u⁻¹ : ZMod Q)
    let y₂ := ((k : ZMod Q) * (C₂.val : ZMod Q)) * (↑u⁻¹ : ZMod Q)
    have hy₁ : f₁ y₁ = (k : ZMod m₁) * C₁ * (↑u₁⁻¹ : ZMod m₁) := by
      simp only [y₁, map_mul, map_natCast, ZMod.natCast_zmod_val]
      rfl
    have hy₂ : f₂ y₂ = (k : ZMod m₂) * C₂ * (↑u₂⁻¹ : ZMod m₂) := by
      simp only [y₂, map_mul, map_natCast, ZMod.natCast_zmod_val]
      rfl
    rw [hf₁, hf₂, inversePhase_unit, inversePhase_unit, inversePhase_unit, ← hy₁, ← hy₂]
    rw [show f₁ = ZMod.castHom hd₁ (ZMod m₁) from rfl, ← stdAddChar_lift_modulus hmul₁,
      show f₂ = ZMod.castHom hd₂ (ZMod m₂) from rfl, ← stdAddChar_lift_modulus hmul₂]
    have hconj (z : ZMod Q) : conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
      rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [hconj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    congr 1
    calc
      _ = (k : ZMod Q) * ((p₂ : ZMod Q) * (C₁.val : ZMod Q) -
          (p₁ : ZMod Q) * (C₂.val : ZMod Q)) * (↑u⁻¹ : ZMod Q) := by dsimp only [y₁, y₂]; ring
      _ = _ := by rw [reverseCorrelationFrequency_lift h₁ h₂ h s]; unfold c; ring
  · have hbad : ¬ IsUnit (f₁ x) ∨ ¬ IsUnit (f₂ x) := by
      by_contra! hh
      apply hx
      have h₁v : IsUnit (x.val : ZMod m₁) := by
        have hv : f₁ x = (x.val : ZMod m₁) := ZMod.cast_eq_val x
        exact hv ▸ hh.1
      have h₂v : IsUnit (x.val : ZMod m₂) := by
        have hv : f₂ x = (x.val : ZMod m₂) := ZMod.cast_eq_val x
        exact hv ▸ hh.2
      have hc₁ := (ZMod.isUnit_iff_coprime x.val m₁).mp h₁v
      have hc₂ := (ZMod.isUnit_iff_coprime x.val m₂).mp h₂v
      have hdiv : Q ∣ m₁ * m₂ := ⟨a * r, by dsimp only [m₁, m₂, Q]; ac_rfl⟩
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime x.val Q).mpr ((hc₁.mul_right hc₂).coprime_dvd_right hdiv)
    classical
    rcases hbad with hh | hh <;> simp [inversePhase, hx, hh]

#print axioms reverse_inversePhase_correlation

end Erdos1107Research
