import InverseSumCRT
import Mathlib.Data.Nat.Squarefree

namespace Erdos1107Research

private theorem jacobiUnit_crt {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (h : q.Coprime r) (u : (ZMod (q * r))ˣ) :
    jacobiUnit (q * r) u = jacobiUnit q (crtUnits h u).1 * jacobiUnit r (crtUnits h u).2 := by
  let d := (u : ZMod (q * r)).val
  let e := ZMod.chineseRemainder h
  have he : e (u : ZMod (q * r)) = (d : ZMod q × ZMod r) := by
    rw [← map_natCast e, ZMod.natCast_zmod_val]
  have hx : ((crtUnits h u).1 : ZMod q).val = d % q := by
    have hval : ((crtUnits h u).1 : ZMod q) = (d : ZMod q) := congrArg Prod.fst he
    rw [hval, ZMod.val_natCast]
  have hy : ((crtUnits h u).2 : ZMod r).val = d % r := by
    have hval : ((crtUnits h u).2 : ZMod r) = (d : ZMod r) := congrArg Prod.snd he
    rw [hval, ZMod.val_natCast]
  change (jacobiSym (d : ℤ) (q * r) : ℂ) =
    (jacobiSym (((crtUnits h u).1 : ZMod q).val : ℤ) q : ℂ) *
      (jacobiSym (((crtUnits h u).2 : ZMod r).val : ℤ) r : ℂ)
  rw [hx, hy, Int.natCast_mod, Int.natCast_mod, ← jacobiSym.mod_left, ← jacobiSym.mod_left,
    jacobiSym.mul_right, Int.cast_mul]

/-- The Salié sum factors at coprime moduli. At second argument zero this is
the factorization of the finite Fourier transform of the Jacobi symbol. -/
theorem salieStandard_crt {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (h : q.Coprime r) (a b : ℕ) :
    salieStandard (q * r) a b =
      salieStandard q (reciprocalFactor q r h * a) (reciprocalFactor q r h * b) *
      salieStandard r (reciprocalFactor r q h.symm * a) (reciprocalFactor r q h.symm * b) := by
  exact twistedInverseSum_crt h _ _ _ (jacobiUnit_crt h) a b

#print axioms salieStandard_crt

/-- The finite Fourier sum of the Jacobi symbol, with the standard additive phase. -/
noncomputable def jacobiFourierSum (q : ℕ) [NeZero q] (k : ZMod q) : ℂ :=
  ∑ x : ZMod q, (jacobiSym x.val q : ℂ) * ZMod.stdAddChar (k * x)

theorem jacobiFourierSum_eq_salieStandard {q : ℕ} [NeZero q] (k : ZMod q) :
    jacobiFourierSum q k = salieStandard q k 0 := by
  classical
  let F (x : ZMod q) := (jacobiSym x.val q : ℂ) * ZMod.stdAddChar (k * x)
  let e : (ZMod q)ˣ ≃ {x : ZMod q // IsUnit x} :=
    ⟨fun u => ⟨u, u.isUnit⟩, fun x => x.property.unit,
      fun u => Units.ext u.isUnit.unit_spec, fun x => Subtype.ext x.property.unit_spec⟩
  change (∑ x : ZMod q, F x) = _
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x), F x := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : IsUnit x
      · simp [hx]
      · have hz : jacobiSym x.val q = 0 := by
          rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
          intro h
          apply hx
          simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val q).mpr h
        simp only [hx, F, hz, Int.cast_zero, zero_mul, if_false]
    _ = ∑ x : {x : ZMod q // IsUnit x}, F x.val := by
      rw [Finset.sum_subtype (p := fun x : ZMod q => IsUnit x) _ (by simp)]
    _ = _ := by
      simp only [salieStandard, zero_mul, add_zero]
      exact (Equiv.sum_comp e (fun x => F x.val)).symm

/-- The Fourier sum at a prime has square-root magnitude at most and vanishes
at zero frequency. -/
theorem jacobiFourierSum_prime_estimates {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) :
    (∀ k : ZMod p, ‖jacobiFourierSum p k‖ ≤ Real.sqrt p) ∧ jacobiFourierSum p 0 = 0 := by
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hpchar : ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp₂
  have hχ₁ : χ ≠ 1 := (MulChar.ringHomComp_ne_one_iff
    (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr
    (quadraticChar_ne_one hpchar)
  have hχ₂ : χ.IsQuadratic := MulChar.IsQuadratic.comp (quadraticChar_isQuadratic (ZMod p)) _
  have hx (x : ZMod p) : (jacobiSym x.val p : ℂ) = χ x := by
    change _ = ((quadraticChar (ZMod p) x : ℤ) : ℂ)
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzero : jacobiFourierSum p 0 = 0 := by
    simp only [jacobiFourierSum, hx, zero_mul, AddChar.map_zero_eq_one, mul_one,
      MulChar.sum_eq_zero_of_ne_one hχ₁]
  refine ⟨fun k => ?_, hzero⟩
  by_cases hk : k = 0
  · rw [hk, hzero, norm_zero]
    positivity
  · let ψ := ZMod.stdAddChar (N := p)
    have hψ : (ψ.mulShift k).IsPrimitive := by
      intro t ht
      rw [AddChar.mulShift_mulShift]
      exact ZMod.isPrimitive_stdAddChar p (mul_ne_zero hk ht)
    have hgauss : jacobiFourierSum p k = gaussSum χ (ψ.mulShift k) := by
      simp only [jacobiFourierSum, gaussSum, hx, AddChar.mulShift_apply, ψ]
    have hnorm : ‖χ (-1)‖ = 1 := by
      change ‖((quadraticChar (ZMod p) (-1) : ℤ) : ℂ)‖ = 1
      rcases quadraticChar_dichotomy (show (-1 : ZMod p) ≠ 0 by simp) with h | h <;> simp [h]
    have hsq := congrArg norm (gaussSum_sq hχ₁ hχ₂ hψ)
    rw [norm_pow, norm_mul, hnorm, one_mul, Complex.norm_natCast, ZMod.card] at hsq
    exact Real.le_sqrt_of_sq_le (by rw [hgauss, hsq])

private theorem jacobiFourierSum_mul {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (h : q.Coprime r) (k : ZMod (q * r)) :
    jacobiFourierSum (q * r) k =
      jacobiFourierSum q (reciprocalFactor q r h * (k.val : ZMod q)) *
      jacobiFourierSum r (reciprocalFactor r q h.symm * (k.val : ZMod r)) := by
  calc
    _ = salieStandard (q * r) (k.val : ZMod (q * r)) 0 := by
      rw [ZMod.natCast_zmod_val, jacobiFourierSum_eq_salieStandard]
    _ = _ := by
      simpa only [Nat.cast_zero, mul_zero, jacobiFourierSum_eq_salieStandard] using
        salieStandard_crt h k.val 0

/-- At odd squarefree moduli the Jacobi Fourier sum has a square-root bound
and zero mean whenever the modulus exceeds one. -/
theorem jacobiFourierSum_squarefree_estimates (q : ℕ) :
    ∀ [NeZero q], Odd q → Squarefree q →
      (∀ k : ZMod q, ‖jacobiFourierSum q k‖ ≤ Real.sqrt q) ∧
        (q ≠ 1 → jacobiFourierSum q 0 = 0) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero =>
    rintro ⟨h⟩
    exact (h rfl).elim
  | one =>
    intro _ _ _
    refine ⟨fun k => ?_, fun h => (h rfl).elim⟩
    have h : ∀ x : ZMod 1, k * x = 0 := fun _ => Subsingleton.elim _ _
    simp only [jacobiFourierSum, jacobiSym.one_right, Int.cast_one, one_mul, h,
      AddChar.map_zero_eq_one, Finset.sum_const, Nat.smul_one_eq_cast,
      Finset.card_univ, ZMod.card, Nat.cast_one, norm_one, Real.sqrt_one, le_rfl]
  | prime_pow p j hp hj =>
    intro hz ho hs
    have h1 : j = 1 := ((Nat.squarefree_pow_iff hp.ne_one hj.ne').mp hs).2
    subst j
    revert hz ho hs
    rw [pow_one]
    intro _ ho _
    have : Fact p.Prime := ⟨hp⟩
    have hp₂ : p ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd (2 : ℕ)) ho
    obtain ⟨hbound, hzero⟩ := jacobiFourierSum_prime_estimates hp₂
    exact ⟨hbound, fun _ => hzero⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ ho hs
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rcases Nat.odd_mul.mp ho with ⟨haodd, hbodd⟩
    rcases (Nat.squarefree_mul hab).mp hs with ⟨hasf, hbsf⟩
    obtain ⟨haK, ha0⟩ := iha haodd hasf
    obtain ⟨hbK, _⟩ := ihb hbodd hbsf
    refine ⟨fun k => ?_, fun _ => ?_⟩
    · rw [jacobiFourierSum_mul hab, norm_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
      exact mul_le_mul (haK _) (hbK _) (norm_nonneg _) (Real.sqrt_nonneg _)
    · simp only [jacobiFourierSum_mul hab, ZMod.val_zero, Nat.cast_zero, mul_zero,
        ha0 (by omega : a ≠ 1), zero_mul]

#print axioms jacobiFourierSum_eq_salieStandard
#print axioms jacobiFourierSum_squarefree_estimates

end Erdos1107Research
