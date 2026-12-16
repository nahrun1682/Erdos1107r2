import ReverseCorrelationPhase
import BilinearCorrelationBound
import CorrelationFrequencyGCD

namespace Erdos1107Research

open scoped BigOperators ComplexConjugate

/-- The gcd bound for the frequency after completing in b. -/
theorem reverseCorrelationFrequency_gcd_le {a r P₁ P₂ n : ℕ}
    [NeZero (a * P₁ * P₂)] [NeZero (a * P₁ * P₂ * r)]
    (h : (a * P₁ * P₂).Coprime r) (hn : (4 * n).Coprime (a * P₁ * P₂))
    (s : ZMod r) (hP : P₁ < P₂) :
    let q := a * P₁ * P₂ * r
    (((2 * (n : ZMod q)) * ((P₂ : ZMod q) - (P₁ : ZMod q))) *
      reversePhaseCoefficient h s).val.gcd q ≤ r * (P₂ - P₁) := by
  let m := a * P₁ * P₂
  let q := m * r
  let f := ZMod.castHom (dvd_mul_right m r) (ZMod m)
  have hf : f (reversePhaseCoefficient h s) = 2 :=
    (castHom_eq_nat_val _ _).trans (congrArg Prod.fst (reversePhaseCoefficient_vals h s))
  have hunit : IsUnit (f ((2 * (n : ZMod q)) * reversePhaseCoefficient h s)) := by
    rw [map_mul, map_mul, map_ofNat, map_natCast, hf]
    have hU := (ZMod.isUnit_iff_coprime (4 * n) m).mpr hn
    convert hU using 1
    push_cast
    ring
  simpa only [q, m, mul_assoc, mul_left_comm, mul_comm] using
    (mul_difference_gcd_le _ hP hunit)

/-- A row of the completion in b, whose period depends on the chosen index. -/
noncomputable def reversePrimeRow {a r P : ℕ} [NeZero (a * P * r)]
    (h : (a * P).Coprime r) (s : ZMod r) (n : ℕ) (κ : ℝ) (b : ℕ) : ℂ :=
  inversePhase ((2 * (n : ZMod (a * P * r))) * reversePhaseCoefficient h s) (b : ZMod (a * P * r)) *
    Complex.exp (Complex.I * ((κ / b : ℝ) : ℂ))

/-- The second one-variable correlation estimate, at the common modulus of
the two rows. This includes the mean and the reciprocal weight. -/
theorem norm_reversePrimeRow_correlation_le {a r P₁ P₂ n L N : ℕ}
    [NeZero (a * P₁ * r)] [NeZero (a * P₂ * r)]
    [NeZero (a * P₁ * P₂)] [NeZero (a * P₁ * P₂ * r)]
    (hL : 0 < L) (h₁ : (a * P₁).Coprime r) (h₂ : (a * P₂).Coprime r)
    (h : (a * P₁ * P₂).Coprime r) (hn : (4 * n).Coprime (a * P₁ * P₂))
    (s : ZMod r) (hP : P₁ < P₂) (κ₁ κ₂ : ℝ) :
    let q := a * P₁ * P₂ * r
    let G := r * (P₂ - P₁)
    ‖∑ b ∈ Finset.Ico L (L + N), reversePrimeRow h₁ s n κ₁ b * conj (reversePrimeRow h₂ s n κ₂ b)‖ ≤
      (4 * (q.divisors.card : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) * (G : ℝ) ^ ((1 : ℝ) / 4) *
        (1 + Real.log q) + (N : ℝ) / q * ((q.divisors.card : ℝ) * G)) * (1 + |κ₁ - κ₂| / L) := by
  let q := a * P₁ * P₂ * r
  let d := (2 * (n : ZMod q)) * ((P₂ : ZMod q) - (P₁ : ZMod q)) * reversePhaseCoefficient h s
  have hdiv₁ : a * P₁ * r ∣ q := ⟨P₂, by unfold q; ac_rfl⟩
  have hdiv₂ : a * P₂ * r ∣ q := ⟨P₁, by unfold q; ac_rfl⟩
  have hterm (b : ℕ) :
      reversePrimeRow h₁ s n κ₁ b * conj (reversePrimeRow h₂ s n κ₂ b) =
        inversePhase d (b : ZMod q) * Complex.exp (Complex.I * (((κ₁ - κ₂) / b : ℝ) : ℂ)) := by
    have hc := reverse_inversePhase_correlation h₁ h₂ h hdiv₁ hdiv₂ s (2 * n) (b : ZMod q)
    dsimp only at hc
    simp only [map_natCast, Nat.cast_mul, Nat.cast_ofNat] at hc
    change _ = inversePhase d (b : ZMod q) at hc
    simp only [reversePrimeRow, map_mul, ← exp_inverse_mul_conj κ₁ κ₂ b, ← hc]
    ring
  dsimp only
  simp_rw [hterm]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hg : d.val.gcd q ≤ r * (P₂ - P₁) := reverseCorrelationFrequency_gcd_le h hn s hP
  simpa only [q, Nat.cast_add] using norm_weighted_inversePhase_le hL d (κ₁ - κ₂) hg (N := N)

#print axioms norm_reversePrimeRow_correlation_le

end Erdos1107Research
