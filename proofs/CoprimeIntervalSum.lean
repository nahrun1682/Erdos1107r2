import RamanujanMean
import Mathlib.Algebra.Order.Floor.Div

namespace Erdos1107Research

open scoped BigOperators ArithmeticFunction.Moebius

private theorem sum_interval_multiples {G : Type*} [AddCommMonoid G]
    (f : ℕ → G) (L U d : ℕ) (hd : 0 < d) :
    (∑ a ∈ (Finset.Ico L U).filter (fun a => d ∣ a), f a) =
      ∑ i ∈ Finset.Ico (L ⌈/⌉ d) (U ⌈/⌉ d), f (d * i) := by
  symm
  refine Finset.sum_bij (fun i _ => d * i) (fun i hi => ?_) (fun i _ j _ hij => ?_)
    (fun a ha => ?_) (fun _ _ => rfl)
  · obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(ceilDiv_le_iff_le_mul hd).mp hl, ?_⟩,
      dvd_mul_right _ _⟩
    exact lt_of_not_ge (fun h => (not_le_of_gt hu) ((ceilDiv_le_iff_le_mul hd).mpr h))
  · exact Nat.eq_of_mul_eq_mul_left hd hij
  · obtain ⟨haLU, ⟨i, rfl⟩⟩ := Finset.mem_filter.mp ha
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp haLU
    refine ⟨i, Finset.mem_Ico.mpr ⟨(ceilDiv_le_iff_le_mul hd).mpr hl, ?_⟩, rfl⟩
    exact lt_of_not_ge (fun h => (not_le_of_gt hu) ((ceilDiv_le_iff_le_mul hd).mp h))

/-- Möbius inversion on an interval, keeping the exact endpoints of every
rescaled sum for the subsequent weight and gcd estimates. -/
theorem sum_coprime_interval {q : ℕ} [NeZero q] (L U : ℕ) (f : ℕ → ℂ) :
    (∑ a ∈ Finset.Ico L U, if a.Coprime q then f a else 0) =
      ∑ d ∈ q.divisors, (μ d : ℂ) *
        ∑ i ∈ Finset.Ico (L ⌈/⌉ d) (U ⌈/⌉ d), f (d * i) := by
  classical
  calc
    _ = ∑ a ∈ Finset.Ico L U,
        (∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) else 0) * f a := by
      simp only [sum_moebius_coprime_indicator, ite_mul, one_mul, zero_mul]
    _ = ∑ d ∈ q.divisors, (μ d : ℂ) *
        ∑ a ∈ (Finset.Ico L U).filter (fun a => d ∣ a), f a := by
      simp only [Finset.sum_mul, ite_mul, zero_mul, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [sum_interval_multiples _ _ _ _ (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (NeZero.pos q))]

/-- The cost of removing a coprimality restriction is the divisor count
when all the rescaled interval sums have the same bound. -/
theorem norm_sum_coprime_interval_le {q : ℕ} [NeZero q] (L U : ℕ) (f : ℕ → ℂ) (B : ℝ)
    (hB : ∀ d ∈ q.divisors, ‖∑ i ∈ Finset.Ico (L ⌈/⌉ d) (U ⌈/⌉ d), f (d * i)‖ ≤ B) :
    ‖∑ a ∈ Finset.Ico L U, if a.Coprime q then f a else 0‖ ≤ (q.divisors.card : ℝ) * B := by
  rw [sum_coprime_interval]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ q.divisors, B := by
      apply Finset.sum_le_sum
      intro d hd
      rw [norm_mul]
      have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      exact (mul_le_mul_of_nonneg_right hμ (norm_nonneg _)).trans (by rw [one_mul]; exact hB d hd)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms norm_sum_coprime_interval_le

end Erdos1107Research
