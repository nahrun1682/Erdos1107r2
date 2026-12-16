import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos1107Research

private theorem consecutive_coprime_factors {q u : ℕ} (hq : 0 < q) (h : q ∣ u * (u + 1)) :
    ∃! ab : ℕ × ℕ, ab.1 * ab.2 = q ∧ ab.1 ∣ u ∧ ab.2 ∣ u + 1 := by
  let a := q.gcd u
  let b := q.gcd (u + 1)
  have hab : a * b = q :=
    (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u))).mpr h
  refine ⟨(a, b), ⟨hab, Nat.gcd_dvd_right .., Nat.gcd_dvd_right ..⟩, ?_⟩
  rintro ⟨r, s⟩ ⟨hrs, hr, hs⟩
  change r * s = q at hrs
  have hrs' : 0 < r * s := by simpa [hrs] using hq
  obtain ⟨i, hi⟩ : r ∣ a := Nat.dvd_gcd ⟨s, hrs.symm⟩ hr
  obtain ⟨j, hj⟩ : s ∣ b := Nat.dvd_gcd ⟨r, by simpa [mul_comm] using hrs.symm⟩ hs
  have hij : i * j = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hrs'
    calc
      (r * s) * (i * j) = (r * i) * (s * j) := by ring
      _ = (r * s) * 1 := by rw [← hi, ← hj, hab, hrs, mul_one]
  have hi₁ : i = 1 := Nat.eq_one_of_dvd_one ⟨j, hij.symm⟩
  have hj₁ : j = 1 := Nat.eq_one_of_dvd_one ⟨i, by simpa [mul_comm] using hij.symm⟩
  subst i j
  exact Prod.ext (by simpa using hi.symm) (by simpa using hj.symm)

private theorem castHom_eq_natCast_val {q m : ℕ} [NeZero q] (hm : m ∣ q) (x : ZMod q) :
    ZMod.castHom hm (ZMod m) x = (x.val : ZMod m) := by
  change (ZMod.cast x : ZMod m) = x.val
  exact ZMod.cast_eq_val x

/-- A square root of 1 modulo an odd modulus prescribes a unique factorization.
The first factor carries the positive sign and the second the negative sign. -/
theorem square_root_one_factors {q : ℕ} [NeZero q] (hodd : Nat.Coprime 2 q)
    (x : ZMod q) (hx : x ^ 2 = 1) :
    ∃! ab : ℕ × ℕ, ab.1 * ab.2 = q ∧
      ab.1.Coprime ab.2 ∧ (x.val : ZMod ab.1) = 1 ∧ (x.val : ZMod ab.2) = -1 := by
  let two : (ZMod q)ˣ := ((ZMod.isUnit_iff_coprime 2 q).mpr hodd).unit
  have htwo : (two : ZMod q) = 2 := IsUnit.unit_spec _
  let u := ((↑two⁻¹ : ZMod q) * (x - 1)).val
  have hu : (u : ZMod q) = (↑two⁻¹ : ZMod q) * (x - 1) := ZMod.natCast_zmod_val _
  have hux : x = 2 * (u : ZMod q) + 1 := by
    rw [hu, ← htwo, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
  rw [hux] at hx
  have hzero : (u : ZMod q) * ((u : ZMod q) + 1) = 0 := by
    have hh : (↑(two ^ 2) : ZMod q) * ((u : ZMod q) * ((u : ZMod q) + 1)) = 0 := by
      rw [pow_two, Units.val_mul, htwo]
      linear_combination hx
    exact (Units.mul_right_eq_zero _).mp hh
  have hdvd : q ∣ u * (u + 1) := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hzero)
  have htest (ab : ℕ × ℕ) (hab : ab.1 * ab.2 = q) :
      ((x.val : ZMod ab.1) = 1 ∧ (x.val : ZMod ab.2) = -1) ↔
        (ab.1 ∣ u ∧ ab.2 ∣ u + 1) := by
    have ha : ab.1 ∣ q := ⟨ab.2, hab.symm⟩
    have hb : ab.2 ∣ q := ⟨ab.1, by simpa [mul_comm] using hab.symm⟩
    have hxcast {m : ℕ} (hm : m ∣ q) : (x.val : ZMod m) = 2 * (u : ZMod m) + 1 := by
      let f := ZMod.castHom hm (ZMod m)
      calc
        _ = f x := (castHom_eq_natCast_val hm x).symm
        _ = f (2 * (u : ZMod q) + 1) := congrArg f hux
        _ = _ := by simp only [f, map_add, map_mul, map_natCast, map_ofNat, map_one]
    let ta : (ZMod ab.1)ˣ := ((ZMod.isUnit_iff_coprime 2 ab.1).mpr (hodd.coprime_dvd_right ha)).unit
    let tb : (ZMod ab.2)ˣ := ((ZMod.isUnit_iff_coprime 2 ab.2).mpr (hodd.coprime_dvd_right hb)).unit
    have hta : (ta : ZMod ab.1) = 2 := IsUnit.unit_spec _
    have htb : (tb : ZMod ab.2) = 2 := IsUnit.unit_spec _
    rw [hxcast ha, hxcast hb, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨ha', hb'⟩
      refine ⟨(Units.mul_right_eq_zero ta).mp ?_, (Units.mul_right_eq_zero tb).mp ?_⟩
      · rw [hta]; linear_combination ha'
      · rw [htb, Nat.cast_add, Nat.cast_one]; linear_combination hb'
    · rintro ⟨ha', hb'⟩
      rw [Nat.cast_add, Nat.cast_one] at hb'
      exact ⟨by rw [ha']; ring, by linear_combination 2 * hb'⟩
  obtain ⟨ab, ⟨hab, hu₁, hu₂⟩, huniq⟩ := consecutive_coprime_factors (NeZero.pos q) hdvd
  have hc : ab.1.Coprime ab.2 :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)).coprime_dvd_left hu₁).coprime_dvd_right hu₂
  refine ⟨ab, ⟨hab, hc, (htest ab hab).mpr ⟨hu₁, hu₂⟩⟩, ?_⟩
  rintro cd ⟨hcd, _, hplus, hminus⟩
  exact huniq cd ⟨hcd, (htest cd hcd).mp ⟨hplus, hminus⟩⟩

/-- CRT gives a square root of 1 with the prescribed signs by subtracting
the two lifted inverse residues. -/
theorem root_from_coprime_factors {a b : ℕ} [NeZero (a * b)] (hab : a.Coprime b) :
    ∃! x : ZMod (a * b),
      (x.val : ZMod a) = 1 ∧ (x.val : ZMod b) = -1 := by
  let e := ZMod.chineseRemainder hab
  have hval (x : ZMod (a * b)) : e x = ((x.val : ZMod a), (x.val : ZMod b)) := by
    change (ZMod.cast x : ZMod a × ZMod b) = _
    rw [ZMod.cast_eq_val]
    rfl
  let x := e.symm (1, -1)
  have hx : ((x.val : ZMod a), (x.val : ZMod b)) = (1, -1) :=
    (hval x).symm.trans (RingEquiv.apply_symm_apply e _)
  refine ⟨x, ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩, ?_⟩
  intro y hy
  apply e.injective
  rw [hval y]
  exact (Prod.ext hy.1 hy.2).trans (RingEquiv.apply_symm_apply e _).symm

/-- The representative `b * b⁻¹ - a * a⁻¹` of the signed CRT root is the
phase used in the bilinear expansion of the Salié sum. -/
theorem root_from_inverse_residues {a b : ℕ} [NeZero (a * b)]
    (hab : a.Coprime b) {i j : ℕ}
    (hi : (b : ZMod a) * (i : ZMod a) = 1)
    (hj : (a : ZMod b) * (j : ZMod b) = 1) :
    let x : ZMod (a * b) := (b : ZMod (a * b)) * i - (a : ZMod (a * b)) * j
    x ^ 2 = 1 ∧ (x.val : ZMod a) = 1 ∧ (x.val : ZMod b) = -1 := by
  intro x
  let e := ZMod.chineseRemainder hab
  have he : e x = ((1 : ZMod a), (-1 : ZMod b)) := by
    dsimp [x]
    simp only [map_sub, map_mul, map_natCast]
    apply Prod.ext
    · change (b : ZMod a) * i - (a : ZMod a) * j = 1
      rw [ZMod.natCast_self, zero_mul, sub_zero, hi]
    · change (b : ZMod b) * i - (a : ZMod b) * j = -1
      rw [ZMod.natCast_self, zero_mul, hj, zero_sub]
  have hv : ((x.val : ZMod a), (x.val : ZMod b)) = (1, -1) := by
    change (↑x.val : ZMod a × ZMod b) = _
    rw [← ZMod.cast_eq_val]
    exact he
  refine ⟨e.injective ?_, congrArg Prod.fst hv, congrArg Prod.snd hv⟩
  rw [map_pow, he, map_one]
  ext <;> simp

#print axioms square_root_one_factors
#print axioms root_from_inverse_residues

open scoped BigOperators

/-- The ordered coprime factorizations of the nonzero modulus. -/
def coprimeFactorPairs (q : ℕ) : Finset (ℕ × ℕ) :=
  q.divisorsAntidiagonal.filter (fun ab => ab.1.Coprime ab.2)

lemma mem_coprimeFactorPairs {q : ℕ} [NeZero q] (ab : ℕ × ℕ) :
    ab ∈ coprimeFactorPairs q ↔ ab.1 * ab.2 = q ∧ ab.1.Coprime ab.2 := by
  simp [coprimeFactorPairs, Nat.mem_divisorsAntidiagonal, NeZero.ne q]

/-- The CRT phase associated to the signs `+1` at `a` and `-1` at `b`. -/
def signedCrtRoot (q a b : ℕ) (hab : a.Coprime b) : ZMod q :=
  (b : ZMod q) * ((↑(ZMod.unitOfCoprime b hab.symm)⁻¹ : ZMod a).val : ℕ) -
    (a : ZMod q) * ((↑(ZMod.unitOfCoprime a hab)⁻¹ : ZMod b).val : ℕ)

private lemma signedCrtRoot_spec {q a b : ℕ} [NeZero q]
    (hab : a.Coprime b) (h : a * b = q) :
    (signedCrtRoot q a b hab) ^ 2 = 1 ∧
      ((signedCrtRoot q a b hab).val : ZMod a) = 1 ∧
      ((signedCrtRoot q a b hab).val : ZMod b) = -1 := by
  subst q
  have : NeZero a := ⟨left_ne_zero_of_mul (NeZero.ne (a * b))⟩
  have : NeZero b := ⟨right_ne_zero_of_mul (NeZero.ne (a * b))⟩
  apply root_from_inverse_residues hab
  · rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime b hab.symm, Units.mul_inv]
  · rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime a hab, Units.mul_inv]

/-- Reindex the residues `x² = 1` by ordered coprime factorizations of the odd
modulus. Applying this to an additive character gives the bilinear phases. -/
theorem sum_square_roots_one_as_factors {q : ℕ} {M : Type*} [NeZero q] [AddCommMonoid M]
    (hodd : Nat.Coprime 2 q) (F : ZMod q → M) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod q => x ^ 2 = 1), F x) =
      ∑ ab : coprimeFactorPairs q,
        F (signedCrtRoot q ab.val.1 ab.val.2 ((mem_coprimeFactorPairs ab.val).mp ab.property).2) := by
  let S := {x : ZMod q // x ^ 2 = 1}
  let f (ab : coprimeFactorPairs q) : S :=
    let h := (mem_coprimeFactorPairs ab.val).mp ab.property
    ⟨signedCrtRoot q ab.val.1 ab.val.2 h.2, (signedCrtRoot_spec h.2 h.1).1⟩
  have hproperty (ab : coprimeFactorPairs q) :
      ab.val.1 * ab.val.2 = q ∧ ab.val.1.Coprime ab.val.2 ∧
        ((f ab).val.val : ZMod ab.val.1) = 1 ∧ ((f ab).val.val : ZMod ab.val.2) = -1 := by
    have h := (mem_coprimeFactorPairs ab.val).mp ab.property
    exact ⟨h.1, h.2, (signedCrtRoot_spec h.2 h.1).2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro ab cd h
      apply Subtype.ext
      obtain ⟨ef, _, huniq⟩ := square_root_one_factors hodd (f ab).val (f ab).property
      have hcd := hproperty cd
      rw [← h] at hcd
      exact (huniq ab.val (hproperty ab)).trans (huniq cd.val hcd).symm
    · intro x
      obtain ⟨ab, ⟨hab, hc, hplus, hminus⟩, _⟩ := square_root_one_factors hodd x.val x.property
      let t : coprimeFactorPairs q := ⟨ab, (mem_coprimeFactorPairs ab).mpr ⟨hab, hc⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      have hroots (q' : ℕ) [NeZero q'] (hq' : ab.1 * ab.2 = q') :
          ∃! y : ZMod q', (y.val : ZMod ab.1) = 1 ∧ (y.val : ZMod ab.2) = -1 := by
        subst q'
        exact root_from_coprime_factors hc
      obtain ⟨y, _, hy⟩ := hroots q hab
      exact (hy _ (hproperty t).2.2).trans (hy _ ⟨hplus, hminus⟩).symm
  rw [Finset.sum_subtype (p := fun x : ZMod q => x ^ 2 = 1) _ (by simp)]
  exact (Equiv.sum_comp (Equiv.ofBijective f hf) (fun x : S => F x.val)).symm

#print axioms sum_square_roots_one_as_factors

end Erdos1107Research
