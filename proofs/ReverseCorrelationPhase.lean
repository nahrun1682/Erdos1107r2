import InverseSumCRT

namespace Erdos1107Research

/-- For the completion in b, the residual coefficient has components 2 and
s + 1 after shifting the phase by its constant residue at b. -/
def reversePhaseCoefficient {a r : ℕ} (h : a.Coprime r) (s : ZMod r) : ZMod (a * r) :=
  (ZMod.chineseRemainder h).symm (2, s + 1)

private theorem reversePhaseCoefficient_vals {a r : ℕ} [NeZero (a * r)] (h : a.Coprime r)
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

end Erdos1107Research
