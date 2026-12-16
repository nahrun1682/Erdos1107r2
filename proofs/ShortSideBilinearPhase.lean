import ShortSideProgressions
import FactorPairReciprocity

namespace Erdos1107Research

open scoped BigOperators

private theorem primitiveJacobi_part {n r : ℕ} (hn : Odd n) (hsf : Squarefree n)
    (hr : 0 < r) (hrn : r < n) :
    let g := n.gcd r
    let s := n / g
    1 < s ∧ Odd s ∧ Squarefree s ∧ s.Coprime g ∧ s.Coprime r := by
  let g := n.gcd r
  let s := n / g
  have hfact : s * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n r)
  have hndvd : s ∣ n := ⟨g, hfact.symm⟩
  have hg : g ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_right n r)
  have hs : 1 < s := by
    have hne : s * g ≠ 0 := by rw [hfact]; exact (lt_trans hr hrn).ne'
    refine lt_of_le_of_ne (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)) (fun h => ?_)
    rw [← h, one_mul] at hfact
    rw [hfact] at hg
    exact (not_le_of_gt hrn) hg
  have hodd : Odd s := (Nat.odd_mul.mp (show Odd (s * g) by rw [hfact]; exact hn)).1
  obtain ⟨hsg, hsq, _⟩ := Nat.squarefree_mul_iff.mp (show Squarefree (s * g) by rw [hfact]; exact hsf)
  have hdvd : s.gcd r ∣ g :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left s r).trans hndvd) (Nat.gcd_dvd_right s r)
  have hcop := hsg.coprime_dvd_right hdvd
  have hsr : s.Coprime r := by
    change s.gcd r = 1
    rw [← Nat.gcd_eq_right (Nat.gcd_dvd_left s r)]
    exact hcop
  exact ⟨hs, hodd, hsq, hsg, hsr⟩

/-- The exact inverse phase and smooth real weight in a row of the
factor-pair expansion, with the long variable a. -/
theorem factorPair_phase_inverse_weight {a b r : ℕ}
    [NeZero a] [NeZero r] [NeZero (a * b)] [NeZero (b * r)]
    [NeZero ((a * b) * r)] [NeZero (a * (b * r))]
    (hab : a.Coprime b) (hbr : b.Coprime r) (h : a.Coprime (b * r))
    (hqr : (a * b).Coprime r) (u : ZMod r) (k : ℕ) (v : ℤ) :
    ZMod.stdAddChar (reciprocalFactor (a * b) r hqr * (k : ZMod (a * b)) *
        signedCrtRoot (a * b) a b hab) *
      ZMod.stdAddChar (reciprocalFactor r (a * b) hqr.symm * (k : ZMod r) * u) *
      ZMod.stdAddChar ((k : ZMod (a * (b * r))) * (v : ZMod (a * (b * r)))) =
      inversePhase ((k : ZMod (b * r)) * bilinearPhaseCoefficient hbr u) (a : ZMod (b * r)) *
        Complex.exp (Complex.I * (((2 * Real.pi * k * ((v : ℝ) + 1) / (b * r)) / a : ℝ) : ℂ)) := by
  rw [factorPair_phase_reciprocity hab hbr h hqr u k v]
  have hphase : inversePhase ((k : ZMod (b * r)) * bilinearPhaseCoefficient hbr u) (a : ZMod (b * r)) =
      ZMod.stdAddChar (reciprocalFactor (b * r) a h.symm * (k : ZMod (b * r)) *
        bilinearPhaseCoefficient hbr u) := by
    let e := ZMod.unitOfCoprime a h
    rw [← show (e : ZMod (b * r)) = (a : ZMod (b * r)) from ZMod.coe_unitOfCoprime _ _,
      inversePhase_unit]
    congr 1
    change _ = (↑e⁻¹ : ZMod (b * r)) * (k : ZMod (b * r)) * bilinearPhaseCoefficient hbr u
    ring
  rw [hphase]
  congr 1
  rw [show (k : ZMod (a * (b * r))) * ((v : ZMod (a * (b * r))) + 1) =
    (((k : ℤ) * (v + 1) : ℤ) : ZMod (a * (b * r))) by
      simp only [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast], ZMod.stdAddChar_coe]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- A full short-side row with the phase from reciprocity and a restriction
periodic in the displayed modulus. The period handles divisibility by the
level and the averaging prime via the factor M. -/
theorem norm_shortSide_bilinear_row_le {n b r M A X : ℕ} [NeZero (b * r)]
    (hn : Odd n) (hsf : Squarefree n) (hrn : r < n)
    (hb : b.Coprime n) (hM : M.Coprime n) (hMpos : 0 < M) (hA : 0 < A)
    (c : ZMod (b * r)) (κ : ℝ) :
    let g := n.gcd r
    let s := n / g
    let W := (b * r) * (4 * g * M)
    ∀ w : ZMod W → ℂ, (∀ x, ‖w x‖ ≤ 1) →
    ‖∑ i ∈ Finset.range X,
        (w ((i + A : ℕ) : ZMod W) *
          oddDenominatorJacobi (n * r) (i + A) * inversePhase c ((i + A : ℕ) : ZMod (b * r))) *
          Complex.exp (Complex.I * ((κ / ((A : ℝ) + i) : ℝ) : ℂ))‖ ≤
        ((W : ℝ) * (Real.sqrt s * (1 + Real.log s))) * (1 + |κ| / A) := by
  let g := n.gcd r
  let s := n / g
  let W := (b * r) * (4 * g * M)
  have hr : 0 < r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (b * r)))
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hr
  have hfact : s * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n r)
  obtain ⟨hs, hso, hssq, hsg, hsr⟩ := primitiveJacobi_part hn hsf hr hrn
  have : NeZero s := ⟨(lt_trans Nat.zero_lt_one (show 1 < s from hs)).ne'⟩
  have hW : 0 < W := by dsimp only [W]; exact Nat.mul_pos (NeZero.pos (b * r)) (by positivity)
  have h4 : Nat.Coprime 4 s := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact hso.coprime_two_left.pow_left _
  have hsdvd : s ∣ n := ⟨g, hfact.symm⟩
  have hWcop : W.Coprime s :=
    ((hb.coprime_dvd_right hsdvd).mul_left hsr.symm).mul_left
      ((h4.mul_left hsg.symm).mul_left (hM.coprime_dvd_right hsdvd))
  have hper : 4 * (g * r) ∣ W := ⟨b * M, by unfold W; ac_rfl⟩
  let f := ZMod.castHom (dvd_mul_right (b * r) (4 * g * M)) (ZMod (b * r))
  change ∀ w : ZMod W → ℂ, (∀ x, ‖w x‖ ≤ 1) → _
  intro w hw
  let weight (x : ZMod W) := w x * inversePhase c (f x)
  have hi (x : ZMod (b * r)) : ‖inversePhase c x‖ ≤ 1 := by
    classical
    unfold inversePhase
    split_ifs
    · rw [ZMod.stdAddChar_apply, Circle.norm_coe]
    · simp
  have hweight (x : ZMod W) : ‖weight x‖ ≤ 1 := by
    unfold weight
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (hw x) (hi (f x)) (norm_nonneg _) zero_le_one
  have hsum := norm_shortSide_weighted_sum_le hs hso hssq hW hper hWcop weight hweight A X hA κ
  have hnum : s * (g * r) = n * r := by rw [← mul_assoc, hfact]
  rw [hnum] at hsum
  simp only [weight, map_natCast] at hsum
  simpa only [W, s, g, mul_assoc, mul_left_comm, mul_comm] using hsum

/-- Sum the explicit short-side row bounds over the shorter dyadic interval.
Each row may have its own endpoints and reciprocal phase. -/
theorem norm_sum_shortSide_rows_le {n r M B : ℕ}
    (hn : Odd n) (hsf : Squarefree n) (hr : 0 < r) (hrn : r < n)
    (T : Finset ℕ) (hT : T ⊆ Finset.Ico B (2 * B)) (row : ℕ → ℂ) (V : ℝ) (hV : 0 ≤ V)
    (hrow : ∀ b ∈ T,
      let g := n.gcd r
      let s := n / g
      let W := (b * r) * (4 * g * M)
      ‖row b‖ ≤ ((W : ℝ) * (Real.sqrt s * (1 + Real.log s))) * (1 + V)) :
    ‖∑ b ∈ T, row b‖ ≤
      8 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 * M * (Real.sqrt n * (1 + Real.log n)) * (1 + V) := by
  let g := n.gcd r
  let s := n / g
  have hgr : g ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_right n r)
  have hs₁ : 1 < s := (primitiveJacobi_part hn hsf hr hrn).1
  have hspos : 0 < (s : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hs₁)
  have hsle : (s : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n g
  have hslog : 0 ≤ Real.log s := Real.log_nonneg (by exact_mod_cast hs₁.le)
  let D := 8 * (B : ℝ) * (r : ℝ) ^ 2 * M * (Real.sqrt n * (1 + Real.log n)) * (1 + V)
  have hnlog : 0 ≤ Real.log n := hslog.trans (Real.log_le_log hspos hsle)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hcard : (T.card : ℝ) ≤ B := by
    have hncard := Finset.card_le_card hT
    rw [Nat.card_Ico, show 2 * B - B = B by omega] at hncard
    exact_mod_cast hncard
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ T, D := by
      apply Finset.sum_le_sum
      intro b hb
      have hbl : (b : ℝ) ≤ 2 * B := by
        exact_mod_cast (Finset.mem_Ico.mp (hT hb)).2.le
      have hgr' : (g : ℝ) ≤ r := by exact_mod_cast hgr
      have hW : (((b * r) * (4 * g * M) : ℕ) : ℝ) ≤ 8 * (B : ℝ) * (r : ℝ) ^ 2 * M := by
        push_cast
        calc
          _ ≤ ((2 * B : ℝ) * r) * (4 * (r : ℝ) * M) := by gcongr
          _ = _ := by ring
      refine (hrow b hb).trans ?_
      change (((((b * r) * (4 * g * M) : ℕ) : ℝ) * (Real.sqrt s * (1 + Real.log s))) * (1 + V)) ≤ D
      unfold D
      have hmain : Real.sqrt s * (1 + Real.log s) ≤ Real.sqrt n * (1 + Real.log n) :=
        mul_le_mul (Real.sqrt_le_sqrt hsle)
          (add_le_add (le_refl _) (Real.log_le_log hspos hsle)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hW hmain (by positivity) (by positivity)) (by positivity)
    _ = (T.card : ℝ) * D := by simp [nsmul_eq_mul]
    _ ≤ (B : ℝ) * D := mul_le_mul_of_nonneg_right hcard hD
    _ = _ := by unfold D; ring

/-- A fixed choice of cutoffs gives a power saving for the short-side
contribution, allowing the level and reciprocal-weight constants. -/
theorem shortSide_dyadic_power_le {n r M B : ℕ}
    (hn : 1 ≤ n) (C V₀ V : ℝ) (hC : 0 ≤ C) (hV₀ : 0 ≤ V₀) (hV : 0 ≤ V)
    (hB : (B : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20))
    (hr : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100))
    (hM : (M : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 100))
    (hκ : V ≤ V₀ * (n : ℝ) ^ ((1 : ℝ) / 100)) :
    8 * (B : ℝ) ^ 2 * (r : ℝ) ^ 2 * M * (Real.sqrt n * (1 + Real.log n)) * (1 + V) ≤
      88 * C * (1 + V₀) * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn₁
  have hlog' : 1 + Real.log n ≤ 11 * (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have h := Real.log_le_rpow_div hnpos.le (show (0 : ℝ) < 1 / 10 by norm_num)
    have hpow := Real.one_le_rpow hn₁ (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    linarith
  have hV' : 1 + V ≤ (1 + V₀) * (n : ℝ) ^ ((1 : ℝ) / 100) := by
    have hpow := Real.one_le_rpow hn₁ (show (0 : ℝ) ≤ 1 / 100 by norm_num)
    nlinarith only [hpow, hκ]
  have hB' : (B : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
    refine (pow_le_pow_left₀ (by positivity) hB 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hr' : (r : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 50) := by
    refine (pow_le_pow_left₀ (by positivity) hr 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  calc
    _ ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 50) *
        (C * (n : ℝ) ^ ((1 : ℝ) / 100)) *
        ((n : ℝ) ^ ((1 : ℝ) / 2) * (11 * (n : ℝ) ^ ((1 : ℝ) / 10))) *
        ((1 + V₀) * (n : ℝ) ^ ((1 : ℝ) / 100)) := by
      rw [Real.sqrt_eq_rpow]
      gcongr
    _ = 88 * C * (1 + V₀) * ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 50) *
        (n : ℝ) ^ ((1 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 10) *
        (n : ℝ) ^ ((1 : ℝ) / 100)) := by ring
    _ ≤ _ := by
      iterate 5 rw [← Real.rpow_add hnpos]
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num))
      positivity

#print axioms factorPair_phase_inverse_weight
#print axioms norm_shortSide_bilinear_row_le
#print axioms norm_sum_shortSide_rows_le
#print axioms shortSide_dyadic_power_le

end Erdos1107Research
