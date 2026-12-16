import JacobiProgression
import SmoothInverseWeight

namespace Erdos1107Research

open scoped BigOperators

/-- Partition an interval of natural numbers into its residue classes. The
inner sums start at the least representative of each class. -/
theorem sum_range_by_residue {G : Type*} [AddCommMonoid G] (f : ℕ → G)
    (W X : ℕ) (hW : 0 < W) :
    (∑ i ∈ Finset.range X, f i) =
      ∑ a ∈ Finset.range W, ∑ j ∈ Finset.range (if a < X then (X - 1 - a) / W + 1 else 0),
        f (W * j + a) := by
  have hmaps : ∀ i ∈ Finset.range X, i % W ∈ Finset.range W :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt i hW)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  apply Finset.sum_congr rfl
  intro a ha
  have haW := Finset.mem_range.mp ha
  have hurd (j : ℕ) :
      j < (if a < X then (X - 1 - a) / W + 1 else 0) ↔ W * j + a < X := by
    by_cases h : a < X
    · rw [if_pos h, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hW, mul_comm j W]
      omega
    · rw [if_neg h]
      omega
  have hmod (j : ℕ) : (W * j + a) % W = a := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt haW]
  symm
  refine Finset.sum_bij (fun j _ => W * j + a) (fun j hj => ?_) (fun j _ l _ hjl => ?_)
    (fun i hi => ?_) (fun _ _ => rfl)
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((hurd j).mp (Finset.mem_range.mp hj)), hmod j⟩
  · apply Nat.eq_of_mul_eq_mul_left hW
    omega
  · obtain ⟨hiX, hiW⟩ := Finset.mem_filter.mp hi
    have hieq : W * (i / W) + a = i := by
      rw [← hiW]
      exact Nat.div_add_mod i W
    have hlt : W * (i / W) + a < X := hieq.symm ▸ Finset.mem_range.mp hiX
    exact ⟨i / W, Finset.mem_range.mpr ((hurd _).mpr hlt), hieq⟩

private theorem progression_mod_of_dvd {M W A : ℕ} (h : M ∣ W) (i : ℕ) :
    (W * i + A) % M = A % M := by
  obtain ⟨d, rfl⟩ := h
  rw [mul_assoc, Nat.mul_add_mod]

/-- The Jacobi factor restricted to odd denominators. -/
noncomputable def oddDenominatorJacobi (u a : ℕ) : ℂ :=
  if Odd a then (jacobiSym u a : ℂ) else 0

private theorem oddDenominatorJacobi_on_progression {q t W A : ℕ}
    (hq : Odd q) (hW : 4 * t ∣ W) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      ∀ i : ℕ, oddDenominatorJacobi (q * t) (W * i + A) =
        z * (jacobiSym ((W * i + A : ℕ) : ℤ) q : ℂ) := by
  have h4 : 4 ∣ W := (dvd_mul_right 4 t).trans hW
  have h2 : 2 ∣ W := (by decide : 2 ∣ 4).trans h4
  have hodd (i : ℕ) : Odd (W * i + A) ↔ Odd A := by
    rw [Nat.odd_iff, Nat.odd_iff, progression_mod_of_dvd h2]
  by_cases ha : Odd A
  · let z : ℂ := (if q % 4 = 3 ∧ A % 4 = 3 then -1 else 1) * (jacobiSym t A : ℂ)
    have hn : ‖(jacobiSym t A : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (t : ℤ) A with h | h | h <;> simp [h]
    refine ⟨z, ?_, fun i => ?_⟩
    · unfold z
      split_ifs <;> simpa only [neg_one_mul, norm_neg, one_mul] using hn
    · let a := W * i + A
      have hao : Odd a := (hodd i).mpr ha
      have ha4 : a % 4 = A % 4 := progression_mod_of_dvd h4 i
      have hperiod : jacobiSym t a = jacobiSym t A := by
        rw [jacobiSym.mod_right' t hao, jacobiSym.mod_right' t ha, progression_mod_of_dvd hW]
      have hrec := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hq) (Nat.odd_iff.mp hao)).symm
      rw [ha4] at hrec
      change (if Odd a then (jacobiSym ((q * t : ℕ) : ℤ) a : ℂ) else 0) =
        z * (jacobiSym (a : ℤ) q : ℂ)
      rw [if_pos hao, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul, hperiod, hrec]
      unfold z
      split_ifs <;> push_cast <;> ring
  · refine ⟨0, by simp, fun i => ?_⟩
    rw [oddDenominatorJacobi, if_neg (fun h => ha ((hodd i).mp h)), zero_mul]

/-- A short-side prefix sum with an arbitrary bounded periodic multiplier,
including the inverse phase and congruence indicators. -/
theorem norm_shortSide_periodic_sum_le {q t W : ℕ} [NeZero q]
    (hq : 1 < q) (ho : Odd q) (hs : Squarefree q)
    (hWpos : 0 < W) (hW : 4 * t ∣ W) (hWq : W.Coprime q)
    (w : ZMod W → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (A X : ℕ) :
    ‖∑ i ∈ Finset.range X,
        w ((i + A : ℕ) : ZMod W) * oddDenominatorJacobi (q * t) (i + A)‖ ≤
      (W : ℝ) * (Real.sqrt q * (1 + Real.log q)) := by
  let F (i : ℕ) := w ((i + A : ℕ) : ZMod W) * oddDenominatorJacobi (q * t) (i + A)
  let B := Real.sqrt q * (1 + Real.log q)
  have hB : 0 ≤ B := by
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (le_of_lt hq))
    dsimp [B]
    positivity
  change ‖∑ i ∈ Finset.range X, F i‖ ≤ _
  rw [sum_range_by_residue F W X hWpos]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Finset.range W, B := by
      apply Finset.sum_le_sum
      intro a _
      let N := if a < X then (X - 1 - a) / W + 1 else 0
      obtain ⟨z, hz, hval⟩ := oddDenominatorJacobi_on_progression (A := a + A) ho hW
      have hterm (i : ℕ) :
          F (W * i + a) =
            (w ((a + A : ℕ) : ZMod W) * z) * (jacobiSym ((W * i + (a + A) : ℕ) : ℤ) q : ℂ) := by
        dsimp only [F]
        rw [show W * i + a + A = W * i + (a + A) by omega, hval]
        have hx : ((W * i + (a + A) : ℕ) : ZMod W) = ((a + A : ℕ) : ZMod W) := by
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [hx, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [norm_mul, norm_mul]
      have hprod : ‖w ((a + A : ℕ) : ZMod W)‖ * ‖z‖ ≤ 1 := by
        simpa only [one_mul] using mul_le_mul (hw _) hz (norm_nonneg _) zero_le_one
      exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans
        (by rw [one_mul]; exact norm_jacobi_progression_sum_le hq ho hs (a + A) W N hWq)
    _ = _ := by simp [B, nsmul_eq_mul]

/-- The short-side periodic sum with the smooth reciprocal factor restored. -/
theorem norm_shortSide_weighted_sum_le {q t W : ℕ} [NeZero q]
    (hq : 1 < q) (ho : Odd q) (hs : Squarefree q)
    (hWpos : 0 < W) (hW : 4 * t ∣ W) (hWq : W.Coprime q)
    (w : ZMod W → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) (A X : ℕ) (hA : 0 < A) (κ : ℝ) :
    ‖∑ i ∈ Finset.range X,
        (w ((i + A : ℕ) : ZMod W) * oddDenominatorJacobi (q * t) (i + A)) *
          Complex.exp (Complex.I * ((κ / ((A : ℝ) + i) : ℝ) : ℂ))‖ ≤
      ((W : ℝ) * (Real.sqrt q * (1 + Real.log q))) * (1 + |κ| / A) := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (le_of_lt hq))
  exact norm_sum_mul_exp_inverse_le _ X (by exact_mod_cast hA) κ _ (by positivity)
    (fun Y _ => norm_shortSide_periodic_sum_le hq ho hs hWpos hW hWq w hw A Y)

#print axioms norm_shortSide_weighted_sum_le

end Erdos1107Research
