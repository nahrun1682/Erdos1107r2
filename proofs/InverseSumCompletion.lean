import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Erdos1107Research

open scoped BigOperators Real ZMod

/-- The Fourier weight of an interval of consecutive integers. -/
noncomputable def intervalFourier {q : ℕ} [NeZero q] (X : ℕ) (k : ZMod q) : ℂ :=
  ∑ j ∈ Finset.range X, ZMod.stdAddChar (k * (j : ZMod q))

/-- Fourier completion of a periodic sum, with its zero frequency isolated.
For the inverse phase the nonzero Fourier coefficients are complete Kloosterman sums. -/
theorem interval_completion {q : ℕ} [NeZero q] (X : ℕ) (f : ZMod q → ℂ) :
    (∑ j ∈ Finset.range X, f (j : ZMod q)) - (X : ℂ) / q * (∑ x : ZMod q, f x) =
      (q : ℂ)⁻¹ * ∑ k ∈ Finset.univ.erase (0 : ZMod q), intervalFourier X k * 𝓕 f k := by
  classical
  have hf (j : ZMod q) : f j = (q : ℂ)⁻¹ * (∑ k : ZMod q, ZMod.stdAddChar (k * j) * 𝓕 f k) := by
    have h := congrArg (fun F : ZMod q → ℂ => F j) ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply f)
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using h.symm
  have hsum : (∑ j ∈ Finset.range X, f (j : ZMod q)) =
      (q : ℂ)⁻¹ * (∑ k : ZMod q, intervalFourier X k * 𝓕 f k) := by
    calc
      _ = ∑ j ∈ Finset.range X, (q : ℂ)⁻¹ * (∑ k : ZMod q, ZMod.stdAddChar (k * (j : ZMod q)) * 𝓕 f k) :=
        Finset.sum_congr rfl fun j _ => hf j
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        simp only [intervalFourier, Finset.sum_mul]
  have hzero : intervalFourier X (0 : ZMod q) = (X : ℂ) := by
    simp [intervalFourier]
  rw [hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q)),
    hzero, ZMod.dft_apply_zero]
  ring

/-- The nonzero Fourier weights have the reciprocal-distance decay used in
completion of incomplete inverse sums. This bound is independent of the interval length. -/
theorem norm_intervalFourier_le {q : ℕ} [NeZero q] (X : ℕ) {k : ZMod q} (hk : k ≠ 0) :
    ‖intervalFourier X k‖ ≤ (q : ℝ) / (2 * |(k.valMinAbs : ℝ)|) := by
  let a := (k.valMinAbs : ℝ)
  let ψ := ZMod.stdAddChar (N := q)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have ha : a ≠ 0 := by
    intro h
    change (k.valMinAbs : ℝ) = 0 at h
    have hh : k.valMinAbs = 0 := by exact_mod_cast h
    apply hk
    simpa only [hh, Int.cast_zero] using k.coe_valMinAbs.symm
  have hsmall : |a| ≤ (q : ℝ) / 2 := by
    have hi := k.valMinAbs_mem_Ioc
    have hlo : -(q : ℝ) < (k.valMinAbs : ℝ) * 2 := by exact_mod_cast hi.1
    have hhi : (k.valMinAbs : ℝ) * 2 ≤ (q : ℝ) := by exact_mod_cast hi.2
    exact abs_le.mpr ⟨by change -((q : ℝ) / 2) ≤ (k.valMinAbs : ℝ); linarith,
      by change (k.valMinAbs : ℝ) ≤ (q : ℝ) / 2; linarith⟩
  have hphase : ψ k = Complex.exp (Complex.I * (2 * π * a / q : ℝ)) := by
    change ZMod.stdAddChar k = _
    rw [← k.coe_valMinAbs, ZMod.stdAddChar_coe]
    congr 1
    dsimp [a]
    push_cast
    ring
  have hden : 4 * |a| / q ≤ ‖ψ k - 1‖ := by
    have harg : |π * a / (q : ℝ)| ≤ π / 2 := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq]
      apply (div_le_iff₀ hq).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hsmall Real.pi_pos.le]
    have hs := Real.mul_abs_le_abs_sin harg
    rw [hphase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
      show (2 * π * a / q) / 2 = π * a / q by ring]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hq] at hs
    have he : (2 / π) * (π * |a| / q) = 2 * |a| / q := by field_simp [Real.pi_ne_zero]
    rw [he] at hs
    calc
      4 * |a| / (q : ℝ) = 2 * (2 * |a| / (q : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by norm_num)
  have hg : intervalFourier X k = ∑ j ∈ Finset.range X, ψ k ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    have h := ψ.map_nsmul_eq_pow j k
    simpa only [nsmul_eq_mul, mul_comm] using h
  have hnorm : ‖ψ k‖ = 1 := by rw [hphase, Complex.norm_exp_I_mul_ofReal]
  have hprod : ‖intervalFourier X k‖ * ‖ψ k - 1‖ ≤ 2 := by
    rw [← norm_mul, hg, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    norm_num [norm_pow, hnorm]
  have hmul := (mul_le_mul_of_nonneg_left hden (norm_nonneg (intervalFourier X k))).trans hprod
  have hmul' : (‖intervalFourier X k‖ * (4 * |a|)) / q ≤ 2 := by
    calc
      _ = ‖intervalFourier X k‖ * (4 * |a| / q) := by ring
      _ ≤ _ := hmul
  change ‖intervalFourier X k‖ ≤ (q : ℝ) / (2 * |a|)
  apply (le_div_iff₀ (mul_pos (by norm_num) (abs_pos.mpr ha))).mpr
  have hbound := (div_le_iff₀ hq).mp hmul'
  nlinarith only [hbound]

#print axioms interval_completion
#print axioms norm_intervalFourier_le

/-- Inverse phase supported on the units. -/
noncomputable def inversePhase {q : ℕ} [NeZero q] (m x : ZMod q) : ℂ := by
  classical
  exact if h : IsUnit x then ZMod.stdAddChar (m * (↑h.unit⁻¹ : ZMod q)) else 0

/-- Complete untwisted Kloosterman sum. -/
noncomputable def completeKloosterman {q : ℕ} [NeZero q] (m d : ZMod q) : ℂ :=
  ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (m * (↑u⁻¹ : ZMod q) + d * (u : ZMod q))

theorem inversePhase_unit {q : ℕ} [NeZero q] (m : ZMod q) (u : (ZMod q)ˣ) :
    inversePhase m (u : ZMod q) = ZMod.stdAddChar (m * (↑u⁻¹ : ZMod q)) := by
  classical
  unfold inversePhase
  rw [dif_pos u.isUnit, show u.isUnit.unit = u from Units.ext u.isUnit.unit_spec]

theorem dft_inversePhase {q : ℕ} [NeZero q] (m k : ZMod q) :
    𝓕 (inversePhase m) k = completeKloosterman m (-k) := by
  classical
  rw [ZMod.dft_apply]
  let f (x : ZMod q) := ZMod.stdAddChar (-(x * k)) * inversePhase m x
  change (∑ x : ZMod q, f x) = _
  have hf : (∑ x : ZMod q, f x) = ∑ x ∈ Finset.univ.filter IsUnit, f x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : IsUnit x
    · simp only [hx, if_true]
    · simp [f, inversePhase, hx]
  let e : (ZMod q)ˣ ≃ {x : ZMod q // IsUnit x} :=
    ⟨fun u => ⟨u, u.isUnit⟩, fun x => x.property.unit,
      fun u => Units.ext u.isUnit.unit_spec, fun x => Subtype.ext x.property.unit_spec⟩
  rw [hf, Finset.sum_subtype (p := IsUnit) _ (by simp), ← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro u _
  change ZMod.stdAddChar (-((u : ZMod q) * k)) * inversePhase m (u : ZMod q) = _
  rw [inversePhase_unit, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- A periodic sum after removing its complete mean, bounded by its nonzero Fourier coefficients. -/
theorem incompletePeriodic_remainder_bound {q : ℕ} [NeZero q] (X : ℕ) (f : ZMod q → ℂ) :
    ‖(∑ x ∈ Finset.range X, f (x : ZMod q)) - (X : ℂ) / q * (∑ x : ZMod q, f x)‖ ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod q), ‖𝓕 f k‖ / (2 * |(k.valMinAbs : ℝ)|) := by
  classical
  rw [interval_completion, norm_mul, norm_inv, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hweight := mul_le_mul_of_nonneg_right
    (norm_intervalFourier_le X (Finset.ne_of_mem_erase hk)) (norm_nonneg (𝓕 f k))
  refine (mul_le_mul_of_nonneg_left hweight (by positivity)).trans_eq ?_
  field_simp

private theorem sum_inversePhase {q : ℕ} [NeZero q] (m : ZMod q) :
    (∑ x : ZMod q, inversePhase m x) = completeKloosterman m 0 := by
  rw [← ZMod.dft_apply_zero, dft_inversePhase, neg_zero]

/-- Incomplete inverse sum after removing its complete-period contribution. -/
theorem incompleteInverse_remainder_bound {q : ℕ} [NeZero q] (X : ℕ) (m : ZMod q) :
    ‖(∑ x ∈ Finset.range X, inversePhase m (x : ZMod q)) -
      (X : ℂ) / q * completeKloosterman m 0‖ ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod q), ‖completeKloosterman m (-k)‖ / (2 * |(k.valMinAbs : ℝ)|) := by
  simpa only [sum_inversePhase, dft_inversePhase] using incompletePeriodic_remainder_bound X (inversePhase m)

#print axioms dft_inversePhase
#print axioms incompleteInverse_remainder_bound

private theorem reciprocal_residue_sum_le_harmonic {q : ℕ} [NeZero q] (f : ZMod q → ℕ)
    (hinj : Function.Injective f) (hf : ∀ k, k ≠ 0 → f k ∈ Finset.Icc 1 q) :
    (∑ k ∈ Finset.univ.erase (0 : ZMod q), (f k : ℝ)⁻¹) ≤ (harmonic q : ℝ) := by
  classical
  let S := Finset.univ.erase (0 : ZMod q)
  have hsubset : S.image f ⊆ Finset.Icc 1 q := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hf k (Finset.ne_of_mem_erase hk)
  calc
    (∑ k ∈ S, (f k : ℝ)⁻¹) = ∑ j ∈ S.image f, (j : ℝ)⁻¹ := by
      symm
      rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
    _ ≤ ∑ j ∈ Finset.Icc 1 q, (j : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun j _ _ => by positivity)
    _ = (harmonic q : ℝ) := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

/-- The reciprocal distances of the nonzero frequencies have logarithmic mass. -/
theorem reciprocalFrequencyMass_le {q : ℕ} [NeZero q] :
    (∑ k ∈ Finset.univ.erase (0 : ZMod q), (|(k.valMinAbs : ℝ)|)⁻¹) ≤ 2 * (1 + Real.log q) := by
  classical
  have hinj : Function.Injective (ZMod.val : ZMod q → ℕ) := by
    intro x y h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun i : ℕ => (i : ZMod q)) h
  have hleft : (∑ k ∈ Finset.univ.erase (0 : ZMod q), (k.val : ℝ)⁻¹) ≤ harmonic q := by
    refine reciprocal_residue_sum_le_harmonic ZMod.val hinj ?_
    intro k hk
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ((ZMod.val_eq_zero k).not.mpr hk),
      (ZMod.val_lt k).le⟩
  have hright : (∑ k ∈ Finset.univ.erase (0 : ZMod q), ((q - k.val : ℕ) : ℝ)⁻¹) ≤ harmonic q := by
    refine reciprocal_residue_sum_le_harmonic (fun k => q - k.val) ?_ ?_
    · intro x y hxy
      change q - x.val = q - y.val at hxy
      have hx := ZMod.val_lt x
      have hy := ZMod.val_lt y
      exact hinj (by omega)
    · intro k _
      exact Finset.mem_Icc.mpr ⟨by have h := ZMod.val_lt k; omega, Nat.sub_le _ _⟩
  have hpoint (k : ZMod q) : (|(k.valMinAbs : ℝ)|)⁻¹ ≤ (k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹ := by
    have hcast : ((k.valMinAbs.natAbs : ℕ) : ℝ) = |(k.valMinAbs : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← hcast, ZMod.valMinAbs_natAbs_eq_min]
    by_cases h : k.val ≤ q - k.val
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod q), ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) :=
      Finset.sum_le_sum fun k _ => hpoint k
    _ ≤ 2 * (harmonic q : ℝ) := by rw [Finset.sum_add_distrib]; linarith only [hleft, hright]
    _ ≤ 2 * (1 + Real.log q) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q) (by norm_num)

/-- Fourier completion loses at most `1 + log q` from a uniform bound on
nonzero Fourier coefficients. -/
theorem incompletePeriodic_le_log {q : ℕ} [NeZero q] (X : ℕ) (f : ZMod q → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k : ZMod q, k ≠ 0 → ‖𝓕 f k‖ ≤ B) :
    ‖(∑ x ∈ Finset.range X, f (x : ZMod q)) - (X : ℂ) / q * (∑ x : ZMod q, f x)‖ ≤
      B * (1 + Real.log q) := by
  classical
  refine (incompletePeriodic_remainder_bound X f).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.univ.erase (0 : ZMod q), (B / 2) * (|(k.valMinAbs : ℝ)|)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ B / (2 * |(k.valMinAbs : ℝ)|) :=
          div_le_div_of_nonneg_right (hK k (Finset.ne_of_mem_erase hk)) (by positivity)
        _ = _ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
    _ = (B / 2) * ∑ k ∈ Finset.univ.erase (0 : ZMod q), (|(k.valMinAbs : ℝ)|)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ (B / 2) * (2 * (1 + Real.log q)) :=
      mul_le_mul_of_nonneg_left reciprocalFrequencyMass_le (by positivity)
    _ = _ := by ring

/-- Logarithmic completion with the nonzero coefficients expressed as Kloosterman sums. -/
theorem incompleteInverse_le_log {q : ℕ} [NeZero q] (X : ℕ) (m : ZMod q) (B : ℝ) (hB : 0 ≤ B)
    (hK : ∀ k : ZMod q, k ≠ 0 → ‖completeKloosterman m (-k)‖ ≤ B) :
    ‖(∑ x ∈ Finset.range X, inversePhase m (x : ZMod q)) -
      (X : ℂ) / q * completeKloosterman m 0‖ ≤ B * (1 + Real.log q) := by
  rw [← sum_inversePhase]
  exact incompletePeriodic_le_log X (inversePhase m) B hB (by simpa only [dft_inversePhase] using hK)

#print axioms incompletePeriodic_le_log
#print axioms incompleteInverse_le_log

end Erdos1107Research
