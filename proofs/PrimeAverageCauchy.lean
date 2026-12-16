import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- The correlation of the two inverse-phase rows indexed by a pair of
averaging primes. The summation index can be a product of two dyadic intervals. -/
noncomputable def rowCorrelation {α β : Type*} (S : Finset β) (K : α → β → ℂ) (p q : α) : ℂ :=
  ∑ s ∈ S, K p s * conj (K q s)

/-- Cauchy-Schwarz for the modulus average. The row phases absorb the absolute
values before Cauchy-Schwarz, leaving ordinary pair correlations to estimate. -/
theorem sum_norm_rows_sq_le_sum_correlations {α β : Type*}
    (P : Finset α) (S : Finset β) (K : α → β → ℂ) :
    (∑ p ∈ P, ‖∑ s ∈ S, K p s‖) ^ 2 ≤
      (S.card : ℝ) * ∑ p ∈ P, ∑ q ∈ P, ‖rowCorrelation S K p q‖ := by
  classical
  let R (p : α) := ∑ s ∈ S, K p s
  let γ (p : α) := if R p = 0 then 0 else conj (R p) / (‖R p‖ : ℂ)
  let v (s : β) := ∑ p ∈ P, γ p * K p s
  have hγ (p : α) : ‖γ p‖ ≤ 1 := by
    by_cases hp : R p = 0
    · simp [γ, hp]
    · have hpos : 0 < ‖R p‖ := norm_pos_iff.mpr hp
      simp [γ, hp, hpos.ne']
  have halign (p : α) : γ p * R p = (‖R p‖ : ℂ) := by
    by_cases hp : R p = 0
    · simp [γ, hp]
    · have hpos : 0 < ‖R p‖ := norm_pos_iff.mpr hp
      have hn : (‖R p‖ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [γ, hp, if_false]
      rw [div_mul_eq_mul_div, mul_comm (conj (R p)) (R p), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hn]
  have hswap : (∑ p ∈ P, (‖R p‖ : ℂ)) = ∑ s ∈ S, v s := by
    simp only [← halign, R, v, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hre : (∑ p ∈ P, ‖R p‖) = ∑ s ∈ S, (v s).re := by
    simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hswap
  have hcorr : (↑(∑ s ∈ S, ‖v s‖ ^ 2) : ℂ) =
      ∑ p ∈ P, ∑ q ∈ P, γ p * conj (γ q) * rowCorrelation S K p q := by
    calc
      _ = ∑ s ∈ S, v s * conj (v s) := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ∑ s ∈ S, ∑ p ∈ P, ∑ q ∈ P, γ p * conj (γ q) * (K p s * conj (K q s)) := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [v, map_sum, map_mul]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ = _ := by
        simp only [rowCorrelation, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
  have hnormsum : (∑ s ∈ S, ‖v s‖ ^ 2) ≤ ∑ p ∈ P, ∑ q ∈ P, ‖rowCorrelation S K p q‖ := by
    have hn : 0 ≤ ∑ s ∈ S, ‖v s‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ = ‖(↑(∑ s ∈ S, ‖v s‖ ^ 2) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hn]
      _ = _ := congrArg norm hcorr
      _ ≤ ∑ p ∈ P, ‖∑ q ∈ P, γ p * conj (γ q) * rowCorrelation S K p q‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p _
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro q _
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hprod : ‖γ p‖ * ‖γ q‖ ≤ 1 := by
          simpa only [one_mul] using mul_le_mul (hγ p) (hγ q) (norm_nonneg _) zero_le_one
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  change (∑ p ∈ P, ‖R p‖) ^ 2 ≤ _
  rw [hre]
  calc
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, (v s).re ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun s => (v s).re)
    _ ≤ (S.card : ℝ) * ∑ s ∈ S, ‖v s‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      rw [← sq_abs (v s).re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
    _ ≤ _ := mul_le_mul_of_nonneg_left hnormsum (by positivity)

#print axioms sum_norm_rows_sq_le_sum_correlations

/-- Separating the equal-prime correlations leaves the part of the squared
average to which the incomplete Kloosterman estimate is applied. -/
theorem sum_norm_rows_sq_le_offdiag {α β : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset β) (K : α → β → ℂ)
    (hK : ∀ p ∈ P, ∀ s ∈ S, ‖K p s‖ ≤ 1) :
    (∑ p ∈ P, ‖∑ s ∈ S, K p s‖) ^ 2 ≤
      (S.card : ℝ) * ((P.card : ℝ) * S.card +
        ∑ p ∈ P, ∑ q ∈ P.erase p, ‖rowCorrelation S K p q‖) := by
  refine (sum_norm_rows_sq_le_sum_correlations P S K).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdiag (p : α) (hp : p ∈ P) : ‖rowCorrelation S K p p‖ ≤ (S.card : ℝ) := by
    unfold rowCorrelation
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ s ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        rw [norm_mul, Complex.norm_conj]
        simpa only [one_mul] using mul_le_mul (hK p hp s hs) (hK p hp s hs) (norm_nonneg _) zero_le_one
      _ = _ := by simp
  calc
    _ ≤ ∑ p ∈ P, ((S.card : ℝ) + ∑ q ∈ P.erase p, ‖rowCorrelation S K p q‖) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_erase_add _ _ hp, add_comm (S.card : ℝ)]
      exact add_le_add (le_refl _) (hdiag p hp)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

#print axioms sum_norm_rows_sq_le_offdiag

/-- Apply the prime average to a rectangle. A uniform bound for the correlation
on each slice yields the off-diagonal saving for the whole rectangle. -/
theorem sum_norm_rows_le_of_rectangle_correlations {ι α β : Type*} [DecidableEq ι]
    (P : Finset ι) (S : Finset α) (T : Finset β) (K : ι → α × β → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hK : ∀ p ∈ P, ∀ x ∈ S ×ˢ T, ‖K p x‖ ≤ 1)
    (hrow : ∀ p ∈ P, ∀ q ∈ P.erase p, ∀ y ∈ T,
      ‖∑ x ∈ S, K p (x, y) * conj (K q (x, y))‖ ≤ (S.card : ℝ) * ε) :
    (∑ p ∈ P, ‖∑ x ∈ S ×ˢ T, K p x‖) ≤
      ((S ×ˢ T).card : ℝ) * Real.sqrt ((P.card : ℝ) + (P.card : ℝ) ^ 2 * ε) := by
  let R := S ×ˢ T
  have hR : (R.card : ℝ) = (T.card : ℝ) * (S.card : ℝ) := by simp [R, Finset.card_product, mul_comm]
  have hcor (p : ι) (hp : p ∈ P) (q : ι) (hq : q ∈ P.erase p) :
      ‖rowCorrelation R K p q‖ ≤ (R.card : ℝ) * ε := by
    change ‖∑ z ∈ S ×ˢ T, K p z * conj (K q z)‖ ≤ _
    rw [Finset.sum_product, Finset.sum_comm]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ y ∈ T, (S.card : ℝ) * ε := Finset.sum_le_sum fun y hy => hrow p hp q hq y hy
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hR, mul_assoc]
  have htotal : (∑ p ∈ P, ∑ q ∈ P.erase p, ‖rowCorrelation R K p q‖) ≤
      (P.card : ℝ) ^ 2 * ((R.card : ℝ) * ε) := by
    calc
      _ ≤ ∑ p ∈ P, (P.card : ℝ) * ((R.card : ℝ) * ε) := by
        apply Finset.sum_le_sum
        intro p hp
        refine (Finset.sum_le_sum fun q hq => hcor p hp q hq).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (by positivity)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hs : (∑ p ∈ P, ‖∑ x ∈ R, K p x‖) ^ 2 ≤
      (R.card : ℝ) ^ 2 * ((P.card : ℝ) + (P.card : ℝ) ^ 2 * ε) := by
    refine (sum_norm_rows_sq_le_offdiag P R K hK).trans ?_
    calc
      _ ≤ (R.card : ℝ) * ((P.card : ℝ) * R.card + (P.card : ℝ) ^ 2 * ((R.card : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) htotal) (by positivity)
      _ = _ := by ring
  change (∑ p ∈ P, ‖∑ x ∈ R, K p x‖) ≤ _
  rw [← Real.sqrt_sq (show 0 ≤ (R.card : ℝ) by positivity), ← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le hs

#print axioms sum_norm_rows_le_of_rectangle_correlations

/-- A power saving for the prime average from a lower bound for the prime
count and the middle-range section estimate. -/
theorem sum_norm_rows_power_saving {ι α β : Type*} [DecidableEq ι]
    (P : Finset ι) (S : Finset α) (T : Finset β) (K : ι → α × β → ℂ)
    {n A C : ℝ} (hn : 1 ≤ n) (hA : 0 < A) (hC : 0 ≤ C)
    (hP : A * n ^ ((1 : ℝ) / 200) ≤ (P.card : ℝ))
    (hK : ∀ p ∈ P, ∀ x ∈ S ×ˢ T, ‖K p x‖ ≤ 1)
    (hrow : ∀ p ∈ P, ∀ q ∈ P.erase p, ∀ y ∈ T,
      ‖∑ x ∈ S, K p (x, y) * conj (K q (x, y))‖ ≤
        (S.card : ℝ) * (C * n ^ (-(1 : ℝ) / 50))) :
    (∑ p ∈ P, ‖∑ x ∈ S ×ˢ T, K p x‖) ≤
      ((S ×ˢ T).card : ℝ) * (P.card : ℝ) * Real.sqrt (A⁻¹ + C) * n ^ (-(1 : ℝ) / 400) := by
  have hnpos : 0 < n := zero_lt_one.trans_le hn
  have hpowpos : 0 < n ^ ((1 : ℝ) / 200) := Real.rpow_pos_of_pos hnpos _
  have hp : 0 < (P.card : ℝ) := (mul_pos hA hpowpos).trans_le hP
  let ε := C * n ^ (-(1 : ℝ) / 50)
  let δ := n ^ (-(1 : ℝ) / 200)
  have hp' : (P.card : ℝ)⁻¹ ≤ A⁻¹ * δ := by
    have hi := (inv_le_inv₀ hp (mul_pos hA hpowpos)).mpr hP
    rw [mul_inv] at hi
    simpa only [δ, show -(1 : ℝ) / 200 = -((1 : ℝ) / 200) by ring, Real.rpow_neg hnpos.le] using hi
  have hε : ε ≤ C * δ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) hC
  have hsum : (P.card : ℝ)⁻¹ + ε ≤ (A⁻¹ + C) * δ := by
    rw [add_mul]
    exact add_le_add hp' hε
  have hsqrt : Real.sqrt δ = n ^ (-(1 : ℝ) / 400) := by
    unfold δ
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnpos.le]
    norm_num
  have hbase := sum_norm_rows_le_of_rectangle_correlations P S T K ε (by unfold ε; positivity) hK hrow
  refine hbase.trans ?_
  rw [show (P.card : ℝ) + (P.card : ℝ) ^ 2 * ε =
      (P.card : ℝ) ^ 2 * ((P.card : ℝ)⁻¹ + ε) by field_simp,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, ← mul_assoc]
  calc
    _ ≤ (((S ×ˢ T).card : ℝ) * (P.card : ℝ)) * Real.sqrt ((A⁻¹ + C) * δ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by positivity), hsqrt]; ring

#print axioms sum_norm_rows_power_saving

end Erdos1107Research
