import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite local density bounds for the diagonal forms on the fixed-level route to Erdős 1107.
Source for the local-density strategy: Blomer, Acta Arith. 114 (2004), Lemma 3.2.
The dyadic root lift is adapted from the accepted reduction
`Erdos1107.erdos_1107.variants.two.R3.H2.R1` (@pRizz).
-/

namespace Erdos1107Research

abbrev Reps (m : ℕ) (a n : ZMod m) :=
  {t : ZMod m × ZMod m × ZMod m // a * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n}

private theorem odd_square_mod_eight {x : ℤ} (hx : x % 2 = 1) :
    x ^ 2 ≡ 1 [ZMOD 8] := by
  apply Int.modEq_iff_dvd.mpr
  have hr : x % 4 = 1 ∨ x % 4 = 3 := by omega
  rcases hr with hr | hr
  · have he : x = 4 * (x / 4) + 1 := by omega
    refine ⟨-(2 * (x / 4) ^ 2 + x / 4), ?_⟩
    generalize x / 4 = j at he ⊢
    rw [he]
    ring
  · have he : x = 4 * (x / 4) + 3 := by omega
    refine ⟨-(2 * (x / 4) ^ 2 + 3 * (x / 4) + 1), ?_⟩
    generalize x / 4 = j at he ⊢
    rw [he]
    ring

private theorem square_root_dyadic {t : ℤ} (ht : t ≡ 1 [ZMOD 8]) (k : ℕ) :
    ∃ z : ℤ, z % 2 = 1 ∧ z ^ 2 ≡ t [ZMOD (2 : ℤ) ^ (k + 3)] := by
  induction k with
  | zero => exact ⟨1, by decide, by simpa using ht.symm⟩
  | succ k ih =>
    obtain ⟨z, hz, he⟩ := ih
    let M : ℤ := 2 ^ k
    have hM : (2 : ℤ) ^ (k + 3) = 8 * M := by
      rw [pow_add]
      norm_num [M, mul_comm]
    have hM' : (2 : ℤ) ^ (k + 1 + 3) = 16 * M := by
      rw [show k + 1 + 3 = k + 4 by omega, pow_add]
      norm_num [M, mul_comm]
    rw [hM] at he
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp he
    obtain ⟨j, hj⟩ : ∃ j : ℤ, z = 1 + 2 * j := ⟨z / 2, by omega⟩
    have hdelta : 4 * M * d ≡ 0 [ZMOD 2] :=
      Int.modEq_zero_iff_dvd.mpr ⟨2 * M * d, by ring⟩
    have hodd := (show z ≡ 1 [ZMOD 2] from hz).add hdelta
    refine ⟨z + 4 * M * d, by simpa [Int.ModEq] using hodd, ?_⟩
    rw [hM']
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-d * j - M * d ^ 2, ?_⟩
    calc
      t - (z + 4 * M * d) ^ 2 =
          (t - z ^ 2) - 8 * M * d * z - 16 * M ^ 2 * d ^ 2 := by ring
      _ = _ := by rw [hd, hj]; ring

private theorem dyadic_completion (a n x y : ℤ) (hn : n ≡ a + 2 [ZMOD 8])
    (hx : x % 2 = 1) (hy : y % 2 = 1) (k : ℕ) :
    ∃ z : ℤ, a * x ^ 2 + y ^ 2 + z ^ 2 ≡ n [ZMOD (2 : ℤ) ^ (k + 3)] := by
  have hr := (hn.sub ((Int.ModEq.refl a).mul (odd_square_mod_eight hx))).sub
    (odd_square_mod_eight hy)
  have ht : n - a * x ^ 2 - y ^ 2 ≡ 1 [ZMOD 8] := by
    convert hr using 1
    ring
  obtain ⟨z, _, hz⟩ := square_root_dyadic ht k
  refine ⟨z, ?_⟩
  convert (Int.ModEq.refl (a * x ^ 2 + y ^ 2)).add hz using 1
  ring

/-- The dyadic density is at least 1/4 for coefficients/cases (125,7) and (25,3). -/
theorem dyadic_count_lower (a n : ℤ) (hn : n ≡ a + 2 [ZMOD 8]) (k : ℕ) :
    (2 ^ (k + 2)) ^ 2 ≤
      Fintype.card (Reps (2 ^ (k + 3)) (a : ZMod (2 ^ (k + 3))) (n : ZMod (2 ^ (k + 3)))) := by
  classical
  let m : ℕ := 2 ^ (k + 3)
  let l : ℕ := 2 ^ (k + 2)
  have hm : m = 2 * l := by
    dsimp [m, l]
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
  have hodd_lt (u : Fin l) : 2 * u.val + 1 < m := by
    have hu := u.isLt
    omega
  have witness (i j : Fin l) : ∃ z : ZMod m,
      (a : ZMod m) * ((2 * i.val + 1 : ℕ) : ZMod m) ^ 2 +
        ((2 * j.val + 1 : ℕ) : ZMod m) ^ 2 + z ^ 2 = (n : ZMod m) := by
    have ho (u : Fin l) : ((2 * u.val + 1 : ℕ) : ℤ) % 2 = 1 := by
      push_cast
      omega
    obtain ⟨z, hz⟩ := dyadic_completion a n (2 * i.val + 1 : ℕ)
      (2 * j.val + 1 : ℕ) hn (ho i) (ho j) k
    have he := (ZMod.intCast_eq_intCast_iff _ _ m).mpr (by simpa [m] using hz)
    exact ⟨(z : ZMod m), by push_cast at he; push_cast; exact he⟩
  let embed (u : Fin l × Fin l) : Reps m (a : ZMod m) (n : ZMod m) :=
    ⟨(↑(2 * u.1.val + 1), ↑(2 * u.2.val + 1), (witness u.1 u.2).choose),
      (witness u.1 u.2).choose_spec⟩
  have hInjective : Function.Injective embed := by
    intro u v h
    have h1 := congrArg (fun t : Reps m (a : ZMod m) (n : ZMod m) => t.val.1.val) h
    have h2 := congrArg (fun t : Reps m (a : ZMod m) (n : ZMod m) => t.val.2.1.val) h
    simp only [embed, ZMod.val_natCast_of_lt (hodd_lt _)] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hcard := Fintype.card_le_of_injective embed hInjective
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two, m, l] using hcard

#print axioms dyadic_count_lower

end Erdos1107Research
