import InverseSumCompletion
import InverseSumCRT
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace Erdos1107Research

open scoped BigOperators ArithmeticFunction.Moebius

private theorem stdAddChar_sum_multiples {q d : ℕ} [NeZero q] (hd : d ∣ q) (c : ZMod q) :
    (∑ x : ZMod q, if d ∣ x.val then ZMod.stdAddChar (c * x) else 0) =
      if q / d ∣ c.val then ((q / d : ℕ) : ℂ) else 0 := by
  classical
  let m := q / d
  have hprod : m * d = q := Nat.div_mul_cancel hd
  have hprod₀ : m * d ≠ 0 := by rw [hprod]; exact NeZero.ne q
  have hd₀ : d ≠ 0 := right_ne_zero_of_mul hprod₀
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd₀
  have : NeZero d := ⟨hd₀⟩
  have : NeZero m := ⟨left_ne_zero_of_mul hprod₀⟩
  let f (y : ZMod m) : ZMod q := ↑(d * y.val : ℕ)
  have hval (y : ZMod m) : (f y).val = d * y.val := by
    apply ZMod.val_natCast_of_lt
    calc
      _ < d * m := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hdpos
      _ = q := (mul_comm _ _).trans hprod
  have hphase (y : ZMod m) :
      ZMod.stdAddChar (c * f y) = ZMod.stdAddChar (y * (c.val : ZMod m)) := by
    have transfer (Q : ℕ) [NeZero Q] (hQ : m * d = Q) (z : ZMod Q) :
        ZMod.stdAddChar (z * (↑(d * y.val : ℕ) : ZMod Q)) =
          ZMod.stdAddChar ((z.val : ZMod m) * y) := by
      subst Q
      simpa only [mul_zero, add_zero, Nat.cast_zero, AddChar.map_zero_eq_one, mul_one,
        Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, mul_left_comm, mul_comm, one_mul] using
        (stdAddChar_crt_nat (q := m) (m := d) (z.val * y.val) 0)
    simpa only [f, mul_comm (c.val : ZMod m) y] using transfer q hprod c
  rw [← Finset.sum_filter]
  calc
    _ = ∑ y : ZMod m, ZMod.stdAddChar (c * f y) := by
      symm
      refine Finset.sum_bij (fun y _ => f y) (fun y _ => ?_) (fun y _ z _ h => ?_)
        (fun x hx => ?_) (fun _ _ => rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; exact dvd_mul_right _ _⟩
      · have he := congrArg ZMod.val h
        rw [hval, hval] at he
        have he' := Nat.eq_of_mul_eq_mul_left hdpos he
        simpa only [ZMod.natCast_zmod_val] using congrArg (fun j : ℕ => (j : ZMod m)) he'
      · obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hx).2
        have ha' : a < m := by
          have hlt := ZMod.val_lt x
          rw [ha, ← hprod, mul_comm m d] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        refine ⟨(a : ZMod m), Finset.mem_univ _, ?_⟩
        unfold f
        rw [ZMod.val_natCast_of_lt ha', ← ha, ZMod.natCast_zmod_val]
    _ = _ := by
      simp_rw [hphase]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m)]
      by_cases h : m ∣ c.val
      · have hz : (c.val : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
        rw [if_pos hz, if_pos h, ZMod.card]
      · have hz : (c.val : ZMod m) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr h
        rw [if_neg hz, if_neg h, Nat.cast_zero]

/-- The inclusion-exclusion indicator for an integer coprime to a fixed modulus. -/
theorem sum_moebius_coprime_indicator {q : ℕ} [NeZero q] (a : ℕ) :
    (∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) else 0) = if a.Coprime q then 1 else 0 := by
  classical
  let g := a.gcd q
  have hg : g ≠ 0 := (Nat.gcd_pos_of_pos_right a (NeZero.pos q)).ne'
  have hfilter : q.divisors.filter (fun d => d ∣ a) = g.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.2 h.1.1, hg⟩,
      fun h => ⟨⟨h.1.trans (Nat.gcd_dvd_right _ _), NeZero.ne q⟩, h.1.trans (Nat.gcd_dvd_left _ _)⟩⟩
  have hμ : (∑ d ∈ g.divisors, (μ d : ℂ)) = if g = 1 then 1 else 0 := by
    change (∑ d ∈ g.divisors, (μ : ArithmeticFunction ℂ) d) = _
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [← Finset.sum_filter, hfilter, hμ]

private theorem sum_moebius_dvd_condition {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ d ∈ q.divisors, if d ∣ x.val then (μ d : ℂ) else 0) = if IsUnit x then 1 else 0 := by
  have hu : IsUnit x ↔ x.val.Coprime q := by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val q)
  simp only [sum_moebius_coprime_indicator, hu]

/-- The zero-frequency complete Kloosterman sum is the Ramanujan sum.
This formula keeps each divisor term with the Möbius sign of its complementary divisor. -/
theorem completeKloosterman_zero_moebius {q : ℕ} [NeZero q] (c : ZMod q) :
    completeKloosterman c 0 =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ c.val then ((q / d : ℕ) : ℂ) else 0) := by
  classical
  have hsum : completeKloosterman c 0 =
      ∑ x : ZMod q, (if IsUnit x then 1 else 0) * ZMod.stdAddChar (c * x) := by
    let e : (ZMod q)ˣ ≃ {x : ZMod q // IsUnit x} :=
      ⟨fun u => ⟨u, u.isUnit⟩, fun x => x.property.unit,
        fun u => Units.ext u.isUnit.unit_spec, fun x => Subtype.ext x.property.unit_spec⟩
    calc
      _ = ∑ x : {x : ZMod q // IsUnit x}, ZMod.stdAddChar (c * x.val) := by
        simp only [completeKloosterman, zero_mul, add_zero]
        exact Equiv.sum_comp ((Equiv.inv (ZMod q)ˣ).trans e)
          (fun x => ZMod.stdAddChar (c * x.val))
      _ = ∑ x ∈ Finset.univ.filter (fun x : ZMod q => IsUnit x), ZMod.stdAddChar (c * x) := by
        symm
        rw [Finset.sum_subtype (p := fun x : ZMod q => IsUnit x) _ (by simp)]
      _ = _ := by rw [Finset.sum_filter]; simp only [ite_mul, one_mul, zero_mul]
  rw [hsum]
  simp_rw [← sum_moebius_dvd_condition, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← stdAddChar_sum_multiples (Nat.mem_divisors.mp hd).1]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_ite, mul_zero]

/-- A bound for the complete mean uniform in the modulus and frequency. -/
theorem norm_completeKloosterman_zero_le {q : ℕ} [NeZero q] (c : ZMod q) :
    ‖completeKloosterman c 0‖ ≤ (q.divisors.card : ℝ) * (c.val.gcd q : ℝ) := by
  rw [completeKloosterman_zero_moebius]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ q.divisors, (c.val.gcd q : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with h
      · rw [norm_mul, Complex.norm_natCast]
        have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        have hdvd : q / d ∣ c.val.gcd q :=
          Nat.dvd_gcd h ⟨d, (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1).symm⟩
        have hle : ((q / d : ℕ) : ℝ) ≤ (c.val.gcd q : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q)) hdvd
        linarith only [mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ ((q / d : ℕ) : ℝ)), hle]
      · simp
    _ = _ := by simp [nsmul_eq_mul]

#print axioms completeKloosterman_zero_moebius
#print axioms norm_completeKloosterman_zero_le

end Erdos1107Research
