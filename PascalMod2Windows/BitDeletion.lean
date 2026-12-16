/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalMod2Windows.Defs
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Bit-Deletion Block Triangularization and Algebraic `GF(4)` Spectrum (`PascalMod2Windows.BitDeletion`)

Generated and checked by AI systems.

Proves:
1. Lucas mod-2 equivalence: `(i + r) &&& (j + c) = 0 ↔ Odd (Nat.choose (i + j + r + c) (i + r))`.
2. Algebraic equivalence `hasGF4Spectrum_iff_roots_in_GF4` and multiplicativity of `IsGF4Poly`.
3. Transpose symmetry of `pascalWindow`.
4. Bit-deletion block triangularization for both `charpoly` and `det` of `pascalWindow r c n`
   whenever `c > r`.
-/

@[expose] public section

namespace PascalMod2Windows

open Polynomial Matrix

/-! ## Section 1: Characteristic-2 Helpers -/

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext n; simp [zmod2_add_self]

lemma zmod2_poly_neg_eq (p : (ZMod 2)[X]) : -p = p := by
  ext n; simp

lemma zmod2_poly_sub_eq_add (p q : (ZMod 2)[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, zmod2_poly_neg_eq]

lemma zmod2_matrix_neg_eq {m n : Type*} (M : Matrix m n (ZMod 2)) : -M = M :=
  Matrix.ext fun i j => zmod2_neg_eq (M i j)

lemma zmod2_poly_matrix_neg_eq {m n : Type*} (M : Matrix m n (ZMod 2)[X]) : -M = M :=
  Matrix.ext fun i j => zmod2_poly_neg_eq (M i j)

lemma zmod2_poly_matrix_add_self {m n : Type*} (M : Matrix m n (ZMod 2)[X]) : M + M = 0 :=
  Matrix.ext fun i j => zmod2_poly_add_self (M i j)

lemma zmod2_poly_matrix_sub_eq_add {m n : Type*} (M N : Matrix m n (ZMod 2)[X]) :
    M - N = M + N := by
  rw [sub_eq_add_neg, zmod2_poly_matrix_neg_eq]

lemma zmod2_charmatrix_eq {n : Type*} [DecidableEq n] [Fintype n] (M : Matrix n n (ZMod 2)) :
    M.charmatrix = Matrix.scalar n (X : (ZMod 2)[X]) + M.map C := by
  unfold Matrix.charmatrix
  rw [zmod2_poly_matrix_sub_eq_add]
  rfl

/-! ## Section 2: Lucas Mod-2 Binomial Equivalence -/

lemma nat_and_eq_zero_iff_odd_choose (u v : ℕ) :
    (u &&& v) = 0 ↔ Odd (Nat.choose (u + v) u) := by
  induction hsum : u + v using Nat.strong_induction_on generalizing u v with
  | h s ih =>
    by_cases h0 : s = 0
    · subst h0
      have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst hu; subst hv
      simp
    · have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := u + v) (k := u)
      have hdiv_and : (u &&& v) = 0 ↔ (u % 2 &&& v % 2) = 0 ∧ (u / 2 &&& v / 2) = 0 := by
        constructor
        · intro h
          constructor
          · have hb := congrArg (·.testBit 0) h
            rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at hb
            have hu2 : u % 2 < 2 := Nat.mod_lt u (by omega)
            have hv2 : v % 2 < 2 := Nat.mod_lt v (by omega)
            rcases Bool.and_eq_false_iff.mp hb with hu0 | hv0
            · have : u % 2 = 0 := by simp at hu0; omega
              rw [this, Nat.zero_and]
            · have : v % 2 = 0 := by simp at hv0; omega
              rw [this, Nat.and_zero]
          · apply Nat.eq_of_testBit_eq
            intro k
            have hb := congrArg (·.testBit (k + 1)) h
            simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hb ⊢
            exact hb
        · rintro ⟨h1, h2⟩
          apply Nat.eq_of_testBit_eq
          intro k
          cases k with
          | zero =>
            rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero]
            have hu2 : u % 2 < 2 := Nat.mod_lt u (by omega)
            have hv2 : v % 2 < 2 := Nat.mod_lt v (by omega)
            by_cases hu1 : u % 2 = 1
            · have hv0 : v % 2 ≠ 1 := by
                intro hv1; rw [hu1, hv1] at h1; exact absurd h1 (by decide)
              simp [hv0]
            · simp [hu1]
          | succ k =>
            have hb := congrArg (·.testBit k) h2
            simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hb ⊢
            exact hb
      rw [hdiv_and]
      have hu2 : u % 2 < 2 := Nat.mod_lt u (by omega)
      have hv2 : v % 2 < 2 := Nat.mod_lt v (by omega)
      rw [Nat.odd_iff]
      have hmod' : Nat.choose (u + v) u % 2 =
          ((Nat.choose ((u + v) % 2) (u % 2)) * (Nat.choose ((u + v) / 2) (u / 2))) % 2 := hmod
      rw [← hsum, hmod']
      interval_cases hu_m : u % 2 <;> interval_cases hv_m : v % 2
      · have hsum_m : (u + v) % 2 = 0 := by omega
        have hsum_d : (u + v) / 2 = u / 2 + v / 2 := by omega
        rw [hsum_m, hsum_d]
        simp only [Nat.choose_zero_right, one_mul]
        have hlt : u / 2 + v / 2 < s := by omega
        simpa [Nat.odd_iff] using ih (u / 2 + v / 2) hlt (u / 2) (v / 2) rfl
      · have hsum_m : (u + v) % 2 = 1 := by omega
        have hsum_d : (u + v) / 2 = u / 2 + v / 2 := by omega
        rw [hsum_m, hsum_d]
        simp only [Nat.choose_zero_right, one_mul]
        have hlt : u / 2 + v / 2 < s := by omega
        simpa [Nat.odd_iff] using ih (u / 2 + v / 2) hlt (u / 2) (v / 2) rfl
      · have hsum_m : (u + v) % 2 = 1 := by omega
        have hsum_d : (u + v) / 2 = u / 2 + v / 2 := by omega
        rw [hsum_m, hsum_d]
        simp only [Nat.choose_self, one_mul]
        have hlt : u / 2 + v / 2 < s := by omega
        simpa [Nat.odd_iff] using ih (u / 2 + v / 2) hlt (u / 2) (v / 2) rfl
      · have hsum_m : (u + v) % 2 = 0 := by omega
        rw [hsum_m]
        simp

/-- Lucas mod-2 equivalence: entry `(i, j)` of `pascalWindow r c n` is `1` iff `C(i+j+r+c, i+r)` is odd. -/
theorem pascalWindow_entry_eq_one_iff_choose_odd (r c n : ℕ) (i j : Fin n) :
    pascalWindow r c n i j = 1 ↔ Odd (Nat.choose (i.1 + j.1 + r + c) (i.1 + r)) := by
  have hrew : i.1 + j.1 + r + c = (i.1 + r) + (j.1 + c) := by omega
  rw [hrew, ← nat_and_eq_zero_iff_odd_choose]
  simp only [pascalWindow, Matrix.of_apply]
  split_ifs with h
  · simp [h]
  · simp [h]

/-! ## Section 3: Algebraic Characterization of `GF(4)`-Splitting Polynomials -/

/-- A polynomial over `ZMod 2` factors into `X`, `X + 1`, and `X^2 + X + 1`. -/
def IsGF4Poly (p : (ZMod 2)[X]) : Prop :=
  ∃ a b d : ℕ, p = X ^ a * (X + 1) ^ b * (X ^ 2 + X + 1) ^ d

lemma isGF4Poly_one : IsGF4Poly 1 := ⟨0, 0, 0, by simp⟩

lemma isGF4Poly_X : IsGF4Poly X := ⟨1, 0, 0, by simp⟩

lemma isGF4Poly_X_add_one : IsGF4Poly (X + 1) := ⟨0, 1, 0, by simp⟩

lemma isGF4Poly_quad : IsGF4Poly (X ^ 2 + X + 1) := ⟨0, 0, 1, by simp⟩

lemma isGF4Poly_mul {p q : (ZMod 2)[X]} (hp : IsGF4Poly p) (hq : IsGF4Poly q) :
    IsGF4Poly (p * q) := by
  rcases hp with ⟨a1, b1, d1, rfl⟩
  rcases hq with ⟨a2, b2, d2, rfl⟩
  exact ⟨a1 + a2, b1 + b2, d1 + d2, by ring⟩

lemma isGF4Poly_pow {p : (ZMod 2)[X]} (hp : IsGF4Poly p) (k : ℕ) :
    IsGF4Poly (p ^ k) := by
  induction k with
  | zero => simpa using isGF4Poly_one
  | succ k ih => rw [pow_succ]; exact isGF4Poly_mul ih hp

lemma isGF4Poly_monic {p : (ZMod 2)[X]} (hp : IsGF4Poly p) : p.Monic := by
  rcases hp with ⟨a, b, d, rfl⟩
  have h1 : (X : (ZMod 2)[X]).Monic := monic_X
  have h2 : (X + 1 : (ZMod 2)[X]).Monic := monic_X_add_C 1
  have h3 : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
    have : (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) := by ring
    rw [this]
    exact (monic_X_pow 2).add_of_left (by compute_degree!)
  exact ((h1.pow a).mul (h2.pow b)).mul (h3.pow d)

lemma zmod2_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  unfold Polynomial.Monic
  have hne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  generalize p.leadingCoeff = c at hne ⊢
  fin_cases c
  · exact absurd rfl hne
  · rfl

lemma zmod2_quad_irreducible : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by intro h; simp [h] at hdeg
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · have ha0 : a ≠ 0 := fun h => hne (by simp [h] at hab; exact hab)
    have hb0 : b ≠ 0 := fun h => hne (by simp [h] at hab; exact hab)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hc : a.coeff 0 ≠ 0 := fun h => ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero])
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc : b.coeff 0 ≠ 0 := fun h => hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero])
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hamon : a.Monic := zmod2_monic_of_ne_zero ha0
        have haeq : a = X + C (a.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 =>
            have : a.coeff 1 = a.leadingCoeff := by rw [← ha1]; rfl
            simp [this, hamon.leadingCoeff]
          | k + 2 =>
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < k + 2),
              Polynomial.coeff_X]
        set c := a.coeff 0
        have hev : (X ^ 2 + X + 1 : (ZMod 2)[X]).eval c = 0 := by
          rw [hab, haeq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C, zmod2_add_self, zero_mul]
        have hcsq : c ^ 2 = c := by
          generalize c = x
          fin_cases x <;> rfl
        simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, hcsq, zmod2_add_self, zero_add] at hev
        exact one_ne_zero hev

lemma zmod2_X4_add_X_factor :
    (X ^ 4 + X : (ZMod 2)[X]) = X * (X + 1) * (X ^ 2 + X + 1) := by
  have h : (X : (ZMod 2)[X]) * (X + 1) * (X ^ 2 + X + 1) =
      X ^ 4 + (X ^ 3 + X ^ 3) + (X ^ 2 + X ^ 2) + X := by ring
  rw [h, zmod2_poly_add_self, zmod2_poly_add_self]
  ring

lemma zmod2_poly_monic_dvd_X4_add_X_isGF4Poly {p : (ZMod 2)[X]}
    (hmon : p.Monic) (hirr : Irreducible p) (hdvd : p ∣ X ^ 4 + X) :
    IsGF4Poly p := by
  rw [zmod2_X4_add_X_factor] at hdvd
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  rcases hprime.dvd_or_dvd hdvd with h12 | h3
  · rcases hprime.dvd_or_dvd h12 with h1 | h2
    · have hX : Irreducible (X : (ZMod 2)[X]) := irreducible_X
      have hassoc : Associated p X := hirr.associated_of_dvd hX h1
      have heq : p = X := Polynomial.eq_of_monic_of_associated hmon monic_X hassoc
      rw [heq]; exact isGF4Poly_X
    · have hX1 : Irreducible (X + 1 : (ZMod 2)[X]) := by
        have : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
          rw [map_one, zmod2_poly_sub_eq_add]
        rw [this]
        exact Polynomial.irreducible_X_sub_C (1 : ZMod 2)
      have hassoc : Associated p (X + 1) := hirr.associated_of_dvd hX1 h2
      have heq : p = X + 1 := Polynomial.eq_of_monic_of_associated hmon (monic_X_add_C 1) hassoc
      rw [heq]; exact isGF4Poly_X_add_one
  · have hq : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := zmod2_quad_irreducible
    have hassoc : Associated p (X ^ 2 + X + 1) := hirr.associated_of_dvd hq h3
    have hqmon : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := isGF4Poly_monic isGF4Poly_quad
    have heq : p = X ^ 2 + X + 1 := Polynomial.eq_of_monic_of_associated hmon hqmon hassoc
    rw [heq]; exact isGF4Poly_quad

lemma char2_add_self_of_algebra {K : Type*} [Ring K] [Algebra (ZMod 2) K] (x : K) :
    x + x = 0 := by
  have h2 : (2 : K) = 0 := by
    have hz : (2 : ZMod 2) = 0 := rfl
    have := congrArg (algebraMap (ZMod 2) K) hz
    simpa only [map_ofNat, map_zero] using this
  rw [← two_mul, h2, zero_mul]

lemma isGF4Poly_iff_roots_in_GF4 {p : (ZMod 2)[X]} (hmon : p.Monic) :
    IsGF4Poly p ↔
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
        Polynomial.aeval α p = 0 → α ^ 4 = α := by
  constructor
  · rintro ⟨a, b, d, rfl⟩ K _ _ α hα
    have hchar2 := char2_add_self_of_algebra (K := K)
    simp only [map_mul, map_pow, map_add, map_one, aeval_X, mul_eq_zero, pow_eq_zero_iff'] at hα
    rcases hα with (⟨h0, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩
    · simp [h0]
    · have hα1 : α = 1 := by
        have := congrArg (· + 1) h1
        simpa [add_assoc, hchar2] using this
      simp [hα1]
    · have hα2 : α ^ 2 = α + 1 := by
        have := congrArg (· + (α + 1)) h2
        have hrew : α ^ 2 + α + 1 + (α + 1) = α ^ 2 + (α + α) + (1 + 1) := by ring
        rw [hrew, hchar2 α, hchar2 1, add_zero, add_zero, zero_add] at this
        exact this
      have hα3 : α ^ 3 = 1 := by
        calc α ^ 3 = α * α ^ 2 := by ring
          _ = α * (α + 1) := by rw [hα2]
          _ = α ^ 2 + α := by ring
          _ = (α + 1) + α := by rw [hα2]
          _ = (α + α) + 1 := by ring
          _ = 1 := by rw [hchar2, zero_add]
      calc α ^ 4 = α ^ 3 * α := by ring
        _ = α := by rw [hα3, one_mul]
  · intro hroots
    induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
    | h d ih =>
      by_cases hd0 : d = 0
      · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)
        rw [hp1]; exact isGF4Poly_one
      · have hnotunit : ¬ IsUnit p := by
          intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        have hpne : p ≠ 0 := hmon.ne_zero
        obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hpne
        have hq_mon : q.Monic := zmod2_monic_of_ne_zero hq_irr.ne_zero
        rcases hq_dvd with ⟨r, hr⟩
        have hr_ne : r ≠ 0 := fun h => hpne (by simp [h] at hr; exact hr)
        have hr_mon : r.Monic := zmod2_monic_of_ne_zero hr_ne
        have hq_gf4 : IsGF4Poly q := by
          have : Fact (Irreducible q) := ⟨hq_irr⟩
          let : Field (AdjoinRoot q) := AdjoinRoot.instField
          let α : AdjoinRoot q := AdjoinRoot.root q
          have hαq : Polynomial.aeval α q = 0 := by
            simp [α, Polynomial.aeval_def]
          have hαp : Polynomial.aeval α p = 0 := by
            rw [hr, map_mul, hαq, zero_mul]
          have hα4 : α ^ 4 = α := hroots (AdjoinRoot q) α hαp
          have hα_x4 : Polynomial.aeval α (X ^ 4 + X : (ZMod 2)[X]) = 0 := by
            rw [map_add, map_pow, aeval_X, hα4, char2_add_self_of_algebra]
          have hmin : minpoly (ZMod 2) α = q :=
            (minpoly.eq_of_irreducible_of_monic hq_irr hαq hq_mon).symm
          have hdvd : q ∣ X ^ 4 + X := by
            rw [← hmin]
            exact minpoly.dvd (ZMod 2) α hα_x4
          exact zmod2_poly_monic_dvd_X4_add_X_isGF4Poly hq_mon hq_irr hdvd
        have hr_deg : r.natDegree < d := by
          have hmul_deg : p.natDegree = q.natDegree + r.natDegree := by
            rw [hr, Polynomial.natDegree_mul hq_mon.ne_zero hr_mon.ne_zero]
          have hq_pos : 0 < q.natDegree := hq_irr.natDegree_pos
          omega
        have hr_roots : ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
            Polynomial.aeval α r = 0 → α ^ 4 = α := by
          intro K _ _ α hαr
          exact hroots K α (by rw [hr, map_mul, hαr, mul_zero])
        have hr_gf4 : IsGF4Poly r := ih r.natDegree hr_deg hr_mon hr_roots rfl
        rw [hr]
        exact isGF4Poly_mul hq_gf4 hr_gf4

/-- Algebraic characterization: `HasGF4Spectrum M` iff every eigenvalue in every field extension lies in `GF(4)`. -/
theorem hasGF4Spectrum_iff_roots_in_GF4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    HasGF4Spectrum M ↔
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
        Polynomial.aeval α M.charpoly = 0 → α ^ 4 = α :=
  isGF4Poly_iff_roots_in_GF4 M.charpoly_monic

lemma isGF4Poly_mul_iff {p q : (ZMod 2)[X]} (hp : p.Monic) (hq : q.Monic) :
    IsGF4Poly (p * q) ↔ IsGF4Poly p ∧ IsGF4Poly q := by
  rw [isGF4Poly_iff_roots_in_GF4 (hp.mul hq), isGF4Poly_iff_roots_in_GF4 hp,
    isGF4Poly_iff_roots_in_GF4 hq]
  constructor
  · intro h
    exact ⟨fun K _ _ α hα => h K α (by simp [hα]), fun K _ _ α hα => h K α (by simp [hα])⟩
  · rintro ⟨hp', hq'⟩ K _ _ α hα
    simp only [map_mul, mul_eq_zero] at hα
    rcases hα with hαp | hαq
    · exact hp' K α hαp
    · exact hq' K α hαq

/-! ## Section 4: Transpose Symmetry -/

lemma pascalWindow_transpose (r c n : ℕ) :
    (pascalWindow r c n)ᵀ = pascalWindow c r n := by
  ext i j
  simp only [transpose_apply, pascalWindow, Matrix.of_apply, Nat.and_comm]

lemma pascalWindow_charpoly_comm (r c n : ℕ) :
    (pascalWindow r c n).charpoly = (pascalWindow c r n).charpoly := by
  rw [← Matrix.charpoly_transpose, pascalWindow_transpose]

lemma pascalWindow_det_comm (r c n : ℕ) :
    (pascalWindow r c n).det = (pascalWindow c r n).det := by
  rw [← Matrix.det_transpose, pascalWindow_transpose]

lemma hasGF4Spectrum_comm (r c n : ℕ) :
    HasGF4Spectrum (pascalWindow r c n) ↔ HasGF4Spectrum (pascalWindow c r n) := by
  simp only [HasGF4Spectrum, pascalWindow_charpoly_comm]

/-! ## Section 5: Bit Deletion and Insertion Arithmetic -/

/-- Count of integers `t ∈ [0, m)` whose `e`-th binary bit is `0`. -/
def countBit0 (e m : ℕ) : ℕ :=
  (m / (2 * 2 ^ e)) * 2 ^ e + min (m % (2 * 2 ^ e)) (2 ^ e)

/-- Count of integers `t ∈ [0, m)` whose `e`-th binary bit is `1`. -/
def countBit1 (e m : ℕ) : ℕ :=
  m - countBit0 e m

/-- Count of integers `t ∈ [r, r + n)` whose `e`-th binary bit is `0`. -/
def countBit0Interval (e r n : ℕ) : ℕ :=
  countBit0 e (r + n) - countBit0 e r

/-- Count of integers `t ∈ [r, r + n)` whose `e`-th binary bit is `1`. -/
def countBit1Interval (e r n : ℕ) : ℕ :=
  countBit1 e (r + n) - countBit1 e r

/-- Delete the `e`-th binary bit from `t`. -/
def deleteBit (e t : ℕ) : ℕ :=
  (t / (2 * 2 ^ e)) * 2 ^ e + t % 2 ^ e

/-- Insert bit `b` at position `e` into `x`. -/
def insertBit (e : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  (x / 2 ^ e) * (2 * 2 ^ e) + (if b then 2 ^ e else 0) + x % 2 ^ e

lemma countBit0_le (e m : ℕ) : countBit0 e m ≤ m := by
  unfold countBit0
  have hdiv : 2 * ((m / (2 * 2 ^ e)) * 2 ^ e) + m % (2 * 2 ^ e) = m := by
    have := Nat.div_add_mod m (2 * 2 ^ e)
    linarith
  have hmin : min (m % (2 * 2 ^ e)) (2 ^ e) ≤ m % (2 * 2 ^ e) := min_le_left _ _
  omega

lemma countBit0_add_countBit1 (e m : ℕ) : countBit0 e m + countBit1 e m = m := by
  unfold countBit1
  have := countBit0_le e m
  omega

lemma countBit1_eq (e m : ℕ) :
    countBit1 e m = (m / (2 * 2 ^ e)) * 2 ^ e + (m % (2 * 2 ^ e) - 2 ^ e) := by
  unfold countBit1 countBit0
  have hdiv : 2 * ((m / (2 * 2 ^ e)) * 2 ^ e) + m % (2 * 2 ^ e) = m := by
    have := Nat.div_add_mod m (2 * 2 ^ e)
    linarith
  omega

lemma countBit0_zero (e : ℕ) : countBit0 e 0 = 0 := by
  simp [countBit0]

lemma countBit1_zero (e : ℕ) : countBit1 e 0 = 0 := by
  simp [countBit1, countBit0]

lemma testBit_eq_decide_mod (e t : ℕ) :
    t.testBit e = decide (2 ^ e ≤ t % (2 * 2 ^ e)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have h1 : t % (2 * 2 ^ e) = (t / 2 ^ e % 2) * 2 ^ e + t % 2 ^ e := by
    have hdiv1 := Nat.div_add_mod t (2 ^ e)
    have hdiv2 := Nat.div_add_mod (t / 2 ^ e) 2
    have hlt1 : t % 2 ^ e < 2 ^ e := Nat.mod_lt t hh
    have hlt2 : t / 2 ^ e % 2 < 2 := Nat.mod_lt _ (by omega)
    have hbound : (t / 2 ^ e % 2) * 2 ^ e + t % 2 ^ e < 2 * 2 ^ e := by
      have : t / 2 ^ e % 2 ≤ 1 := by omega
      nlinarith
    have hfull : t = (2 * 2 ^ e) * (t / 2 ^ e / 2) + ((t / 2 ^ e % 2) * 2 ^ e + t % 2 ^ e) := by
      calc t = 2 ^ e * (t / 2 ^ e) + t % 2 ^ e := by linarith
        _ = 2 ^ e * (2 * (t / 2 ^ e / 2) + t / 2 ^ e % 2) + t % 2 ^ e := by rw [hdiv2]
        _ = (2 * 2 ^ e) * (t / 2 ^ e / 2) + ((t / 2 ^ e % 2) * 2 ^ e + t % 2 ^ e) := by ring
    conv_lhs => rw [hfull]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
  have hlt1 : t % 2 ^ e < 2 ^ e := Nat.mod_lt t hh
  have hlt2 : t / 2 ^ e % 2 < 2 := Nat.mod_lt _ (by omega)
  rw [h1]
  interval_cases (t / 2 ^ e % 2)
  · simp [show ¬ (2 ^ e ≤ t % 2 ^ e) by omega]
  · simp

lemma countBit0_succ (e m : ℕ) :
    countBit0 e (m + 1) = countBit0 e m + if m.testBit e then 0 else 1 := by
  rw [testBit_eq_decide_mod]
  unfold countBit0
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : m % (2 * 2 ^ e) < 2 * 2 ^ e := Nat.mod_lt m (by omega)
  by_cases hwrap : m % (2 * 2 ^ e) + 1 = 2 * 2 ^ e
  · have hdiv_s : (m + 1) / (2 * 2 ^ e) = m / (2 * 2 ^ e) + 1 := by
      have hdiv := Nat.div_add_mod m (2 * 2 ^ e)
      have hm1 : m + 1 = (2 * 2 ^ e) * (m / (2 * 2 ^ e) + 1) := by linarith
      rw [hm1, Nat.mul_div_cancel_left _ (by omega)]
    have hmod_s : (m + 1) % (2 * 2 ^ e) = 0 := by
      have hdiv := Nat.div_add_mod m (2 * 2 ^ e)
      have hm1 : m + 1 = (2 * 2 ^ e) * (m / (2 * 2 ^ e) + 1) := by linarith
      rw [hm1, Nat.mul_mod_right]
    rw [hdiv_s, hmod_s]
    have hge : 2 ^ e ≤ m % (2 * 2 ^ e) := by omega
    simp only [decide_eq_true_eq.mpr hge, ↓reduceIte, add_zero, Nat.min_eq_left (Nat.zero_le _)]
    have hmin : min (m % (2 * 2 ^ e)) (2 ^ e) = 2 ^ e := Nat.min_eq_right hge
    rw [hmin]; ring
  · have hlt' : m % (2 * 2 ^ e) + 1 < 2 * 2 ^ e := by omega
    have hdiv_s : (m + 1) / (2 * 2 ^ e) = m / (2 * 2 ^ e) := by
      have hdiv := Nat.div_add_mod m (2 * 2 ^ e)
      have hm1 : m + 1 = (2 * 2 ^ e) * (m / (2 * 2 ^ e)) + (m % (2 * 2 ^ e) + 1) := by linarith
      conv_lhs => rw [hm1]
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt', add_zero]
    have hmod_s : (m + 1) % (2 * 2 ^ e) = m % (2 * 2 ^ e) + 1 := by
      have hdiv := Nat.div_add_mod m (2 * 2 ^ e)
      have hm1 : m + 1 = (2 * 2 ^ e) * (m / (2 * 2 ^ e)) + (m % (2 * 2 ^ e) + 1) := by linarith
      conv_lhs => rw [hm1]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt']
    rw [hdiv_s, hmod_s]
    by_cases hge : 2 ^ e ≤ m % (2 * 2 ^ e)
    · simp only [decide_eq_true_eq.mpr hge, ↓reduceIte, add_zero]
      omega
    · simp only [decide_eq_false_iff_not.mpr hge, Bool.false_eq_true, ↓reduceIte]
      omega

lemma countBit1_succ (e m : ℕ) :
    countBit1 e (m + 1) = countBit1 e m + if m.testBit e then 1 else 0 := by
  have h0 := countBit0_add_countBit1 e m
  have h1 := countBit0_add_countBit1 e (m + 1)
  have hs := countBit0_succ e m
  cases hb : m.testBit e <;> simp [hb] at hs ⊢ <;> omega

lemma countBit0_mono (e : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    countBit0 e m₁ ≤ countBit0 e m₂ := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => rw [countBit0_succ]; omega

lemma countBit1_mono (e : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    countBit1 e m₁ ≤ countBit1 e m₂ := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => rw [countBit1_succ]; omega

lemma countBit0Interval_add_countBit1Interval (e r n : ℕ) :
    countBit0Interval e r n + countBit1Interval e r n = n := by
  unfold countBit0Interval countBit1Interval
  have h0 := countBit0_mono e (Nat.le_add_right r n)
  have h1 := countBit1_mono e (Nat.le_add_right r n)
  have hs1 := countBit0_add_countBit1 e r
  have hs2 := countBit0_add_countBit1 e (r + n)
  omega

lemma insertBit_div_two_pow (e : ℕ) (b : Bool) (x : ℕ) :
    insertBit e b x / (2 * 2 ^ e) = x / 2 ^ e := by
  unfold insertBit
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : (if b then 2 ^ e else 0) + x % 2 ^ e < 2 * 2 ^ e := by
    have := Nat.mod_lt x hh
    cases b <;> simp <;> omega
  rw [add_assoc, mul_comm (x / 2 ^ e), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]

lemma insertBit_mod_two_mul_pow (e : ℕ) (b : Bool) (x : ℕ) :
    insertBit e b x % (2 * 2 ^ e) = (if b then 2 ^ e else 0) + x % 2 ^ e := by
  unfold insertBit
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : (if b then 2 ^ e else 0) + x % 2 ^ e < 2 * 2 ^ e := by
    have := Nat.mod_lt x hh
    cases b <;> simp <;> omega
  rw [add_assoc, mul_comm (x / 2 ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma insertBit_mod_pow (e : ℕ) (b : Bool) (x : ℕ) :
    insertBit e b x % 2 ^ e = x % 2 ^ e := by
  unfold insertBit
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : x % 2 ^ e < 2 ^ e := Nat.mod_lt x hh
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    have hrew : (x / 2 ^ e) * (2 * 2 ^ e) + x % 2 ^ e = 2 ^ e * (2 * (x / 2 ^ e)) + x % 2 ^ e := by ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · simp only [↓reduceIte]
    have hrew : (x / 2 ^ e) * (2 * 2 ^ e) + 2 ^ e + x % 2 ^ e =
        2 ^ e * (2 * (x / 2 ^ e) + 1) + x % 2 ^ e := by ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma insertBit_testBit_self (e : ℕ) (b : Bool) (x : ℕ) :
    (insertBit e b x).testBit e = b := by
  rw [testBit_eq_decide_mod, insertBit_mod_two_mul_pow]
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : x % 2 ^ e < 2 ^ e := Nat.mod_lt x hh
  cases b
  · simp [show ¬ (2 ^ e ≤ x % 2 ^ e) by omega]
  · simp

lemma deleteBit_insertBit (e : ℕ) (b : Bool) (x : ℕ) :
    deleteBit e (insertBit e b x) = x := by
  unfold deleteBit
  rw [insertBit_div_two_pow, insertBit_mod_pow]
  have := Nat.div_add_mod x (2 ^ e)
  linarith

lemma insertBit_deleteBit (e t : ℕ) :
    insertBit e (t.testBit e) (deleteBit e t) = t := by
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hlt : t % 2 ^ e < 2 ^ e := Nat.mod_lt t hh
  have hd : deleteBit e t / 2 ^ e = t / (2 * 2 ^ e) := by
    unfold deleteBit
    rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hlt, add_zero]
  have hm : deleteBit e t % 2 ^ e = t % 2 ^ e := by
    unfold deleteBit
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold insertBit
  rw [hd, hm, testBit_eq_decide_mod]
  have hdiv := Nat.div_add_mod t (2 * 2 ^ e)
  have hmod2 : t % (2 * 2 ^ e) < 2 * 2 ^ e := Nat.mod_lt t (by omega)
  have hmod_rel : t % 2 ^ e = t % (2 * 2 ^ e) % 2 ^ e := by
    rw [Nat.mod_mod_of_dvd t (dvd_mul_left (2 ^ e) 2)]
  by_cases hge : 2 ^ e ≤ t % (2 * 2 ^ e)
  · simp only [decide_eq_true_eq.mpr hge, ↓reduceIte]
    have hrem : t % (2 * 2 ^ e) = 2 ^ e + t % 2 ^ e := by
      rw [hmod_rel]
      have h1 : t % (2 * 2 ^ e) = 2 ^ e + (t % (2 * 2 ^ e) - 2 ^ e) := by omega
      have h2 : t % (2 * 2 ^ e) - 2 ^ e < 2 ^ e := by omega
      conv_rhs => rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      omega
    linarith
  · simp only [decide_eq_false_iff_not.mpr hge, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hrem : t % (2 * 2 ^ e) = t % 2 ^ e := by
      have hlt_e : t % (2 * 2 ^ e) < 2 ^ e := by omega
      rw [hmod_rel, Nat.mod_eq_of_lt hlt_e]
    linarith

lemma insertBit_lt_iff_countBit0 (e x m : ℕ) :
    insertBit e false x < m ↔ x < countBit0 e m := by
  unfold insertBit countBit0
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hrx : x % 2 ^ e < 2 ^ e := Nat.mod_lt x hh
  have hrm : m % (2 * 2 ^ e) < 2 * 2 ^ e := Nat.mod_lt m (by omega)
  have hx : x = (x / 2 ^ e) * 2 ^ e + x % 2 ^ e := by
    rw [mul_comm]; exact (Nat.div_add_mod x (2 ^ e)).symm
  have hm : m = (m / (2 * 2 ^ e)) * (2 * 2 ^ e) + m % (2 * 2 ^ e) := by
    rw [mul_comm]; exact (Nat.div_add_mod m (2 * 2 ^ e)).symm
  generalize hx_q : x / 2 ^ e = qx at hx ⊢
  generalize hx_r : x % 2 ^ e = rx at hx hrx ⊢
  generalize hm_q : m / (2 * 2 ^ e) = qm at hm ⊢
  generalize hm_r : m % (2 * 2 ^ e) = rm at hm hrm ⊢
  generalize hpow : 2 ^ e = h at hh hrx hrm hx hm ⊢
  constructor <;> intro hlt
  · by_cases hq : qx < qm
    · have hmul : (qx + 1) * h ≤ qm * h := Nat.mul_le_mul_right h hq
      have h1 : qx * h + rx < (qx + 1) * h := by nlinarith
      omega
    · have hqeq : qx = qm := by
        by_contra hne
        have hgt : qm + 1 ≤ qx := by omega
        have hmul : (qm + 1) * (2 * h) ≤ qx * (2 * h) := Nat.mul_le_mul_right (2 * h) hgt
        nlinarith
      subst hqeq
      rw [hx]
      have : rx < rm := by linarith
      omega
  · by_cases hq : qx < qm
    · have hmul : (qx + 1) * (2 * h) ≤ qm * (2 * h) := Nat.mul_le_mul_right (2 * h) hq
      nlinarith
    · have hqeq : qx = qm := by
        by_contra hne
        have hgt : qm + 1 ≤ qx := by omega
        have hmul : (qm + 1) * h ≤ qx * h := Nat.mul_le_mul_right h hgt
        have hmin : min rm h ≤ h := min_le_right _ _
        nlinarith
      subst hqeq
      rw [hx] at hlt
      have hmin : min rm h ≤ rm := min_le_left _ _
      nlinarith

lemma insertBit_lt_iff_countBit1 (e x m : ℕ) :
    insertBit e true x < m ↔ x < countBit1 e m := by
  rw [countBit1_eq]
  unfold insertBit
  simp only [↓reduceIte]
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hrx : x % 2 ^ e < 2 ^ e := Nat.mod_lt x hh
  have hrm : m % (2 * 2 ^ e) < 2 * 2 ^ e := Nat.mod_lt m (by omega)
  have hx : x = (x / 2 ^ e) * 2 ^ e + x % 2 ^ e := by
    rw [mul_comm]; exact (Nat.div_add_mod x (2 ^ e)).symm
  have hm : m = (m / (2 * 2 ^ e)) * (2 * 2 ^ e) + m % (2 * 2 ^ e) := by
    rw [mul_comm]; exact (Nat.div_add_mod m (2 * 2 ^ e)).symm
  generalize hx_q : x / 2 ^ e = qx at hx ⊢
  generalize hx_r : x % 2 ^ e = rx at hx hrx ⊢
  generalize hm_q : m / (2 * 2 ^ e) = qm at hm ⊢
  generalize hm_r : m % (2 * 2 ^ e) = rm at hm hrm ⊢
  generalize hpow : 2 ^ e = h at hh hrx hrm hx hm ⊢
  constructor <;> intro hlt
  · by_cases hq : qx < qm
    · have hmul : (qx + 1) * h ≤ qm * h := Nat.mul_le_mul_right h hq
      have h1 : qx * h + rx < (qx + 1) * h := by nlinarith
      omega
    · have hqeq : qx = qm := by
        by_contra hne
        have hgt : qm + 1 ≤ qx := by omega
        have hmul : (qm + 1) * (2 * h) ≤ qx * (2 * h) := Nat.mul_le_mul_right (2 * h) hgt
        nlinarith
      subst hqeq
      rw [hx]
      have : h + rx < rm := by linarith
      omega
  · by_cases hq : qx < qm
    · have hmul : (qx + 1) * (2 * h) ≤ qm * (2 * h) := Nat.mul_le_mul_right (2 * h) hq
      nlinarith
    · have hqeq : qx = qm := by
        by_contra hne
        have hgt : qm + 1 ≤ qx := by omega
        have hmul : (qm + 1) * h ≤ qx * h := Nat.mul_le_mul_right h hgt
        have hsub : rm - h < h := by omega
        nlinarith
      subst hqeq
      rw [hx] at hlt
      have : h + rx < rm := by omega
      nlinarith

lemma insertBit_false_add_odd_mul_pow (e k x : ℕ) :
    insertBit e false x + (2 * k + 1) * 2 ^ e = insertBit e true (x + k * 2 ^ e) := by
  unfold insertBit
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hdiv : (x + k * 2 ^ e) / 2 ^ e = x / 2 ^ e + k := by
    rw [Nat.add_mul_div_right x k hh]
  have hmod : (x + k * 2 ^ e) % 2 ^ e = x % 2 ^ e := by
    rw [Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

lemma insertBit_true_add_odd_mul_pow (e k x : ℕ) :
    insertBit e true x + (2 * k + 1) * 2 ^ e = insertBit e false (x + (k + 1) * 2 ^ e) := by
  unfold insertBit
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hdiv : (x + (k + 1) * 2 ^ e) / 2 ^ e = x / 2 ^ e + (k + 1) := by
    rw [Nat.add_mul_div_right x (k + 1) hh]
  have hmod : (x + (k + 1) * 2 ^ e) % 2 ^ e = x % 2 ^ e := by
    rw [Nat.add_mul_mod_self_right]
  rw [hdiv, hmod]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  ring

lemma insertBit_testBit (e : ℕ) (b : Bool) (x j : ℕ) :
    (insertBit e b x).testBit j =
      if j < e then x.testBit j
      else if j = e then b
      else x.testBit (j - 1) := by
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hx := Nat.div_add_mod x (2 ^ e)
  have hxm : x % 2 ^ e < 2 ^ e := Nat.mod_lt x hh
  by_cases hlt : j < e
  · simp only [hlt, ↓reduceIte]
    have hpow : 2 ^ j ∣ 2 ^ e := Nat.pow_dvd_pow 2 hlt.le
    rcases hpow with ⟨q, hq⟩
    have hq_even : 2 ∣ q := by
      have hpow' : 2 ^ (j + 1) ∣ 2 ^ e := Nat.pow_dvd_pow 2 hlt
      rcases hpow' with ⟨q', hq'⟩
      have : q = 2 * q' := by
        have : 2 ^ j * q = 2 ^ j * (2 * q') := by
          calc 2 ^ j * q = 2 ^ e := hq.symm
            _ = 2 ^ (j + 1) * q' := hq'
            _ = 2 ^ j * (2 * q') := by rw [pow_succ]; ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) this
      exact ⟨q', this⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hrew1 : insertBit e b x = 2 ^ e * (2 * (x / 2 ^ e) + if b then 1 else 0) + x % 2 ^ e := by
      unfold insertBit; cases b <;> simp <;> ring
    have hrew2 : x = 2 ^ e * (x / 2 ^ e) + x % 2 ^ e := by linarith
    have hmod_eq : ∀ m : ℕ, (2 ^ e * m + x % 2 ^ e) / 2 ^ j % 2 = (x % 2 ^ e) / 2 ^ j % 2 := by
      intro m
      rw [hq, mul_assoc, Nat.mul_add_div (Nat.two_pow_pos j)]
      rcases hq_even with ⟨q', rfl⟩
      rw [show 2 * q' * m = 2 * (q' * m) by ring, Nat.mul_add_mod]
    rw [hrew1, hmod_eq]
    conv_rhs => rw [hrew2, hmod_eq]
  · by_cases heq : j = e
    · subst heq
      simp only [lt_self_iff_false, ↓reduceIte, insertBit_testBit_self]
    · have hgt : e < j := by omega
      simp only [hlt, heq, ↓reduceIte]
      have h1 : (insertBit e b x) / 2 ^ j = (x / 2 ^ e) / 2 ^ (j - 1 - e) := by
        have hpow : 2 ^ j = (2 * 2 ^ e) * 2 ^ (j - 1 - e) := by
          rw [mul_comm 2, mul_assoc, ← pow_succ', ← pow_add]
          congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, insertBit_div_two_pow]
      have h2 : x / 2 ^ (j - 1) = (x / 2 ^ e) / 2 ^ (j - 1 - e) := by
        have hpow : 2 ^ (j - 1) = 2 ^ e * 2 ^ (j - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1, h2]

lemma insertBit_and_eq_zero_iff (e : ℕ) (b₁ b₂ : Bool) (x y : ℕ) :
    (insertBit e b₁ x &&& insertBit e b₂ y) = 0 ↔
      (b₁ && b₂) = false ∧ (x &&& y) = 0 := by
  constructor
  · intro h
    constructor
    · have hb := congrArg (·.testBit e) h
      simp only [Nat.testBit_and, Nat.zero_testBit, insertBit_testBit_self] at hb
      exact hb
    · apply Nat.eq_of_testBit_eq
      intro j
      by_cases hlt : j < e
      · have hb := congrArg (·.testBit j) h
        simp only [Nat.testBit_and, Nat.zero_testBit, insertBit_testBit, hlt, ↓reduceIte] at hb ⊢
        exact hb
      · have hb := congrArg (·.testBit (j + 1)) h
        have h1 : ¬ (j + 1 < e) := by omega
        have h2 : ¬ (j + 1 = e) := by omega
        simp only [Nat.testBit_and, Nat.zero_testBit, insertBit_testBit, h1, h2, ↓reduceIte,
          Nat.add_sub_cancel] at hb ⊢
        exact hb
  · rintro ⟨hb, hxy⟩
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.zero_testBit, insertBit_testBit]
    split_ifs with hlt heq
    · have h0 := congrArg (·.testBit j) hxy
      simpa [Nat.testBit_and] using h0
    · exact hb
    · have h0 := congrArg (·.testBit (j - 1)) hxy
      simpa [Nat.testBit_and] using h0

/-! ## Section 6: Bit-Deletion Equivalence and Block Triangularization -/

/-- Bijection reordering `[r, r + n)` by placing bit-`e` = `0` elements before bit-`e` = `1` elements. -/
def bitSplitEquiv (e r n : ℕ) :
    Fin (countBit0Interval e r n) ⊕ Fin (countBit1Interval e r n) ≃ Fin n where
  toFun := fun
    | Sum.inl i =>
      ⟨insertBit e false (countBit0 e r + i.1) - r, by
        have hi : countBit0 e r + i.1 < countBit0 e (r + n) := by
          have := i.2; unfold countBit0Interval at this
          have := countBit0_mono e (Nat.le_add_right r n); omega
        have hlt : insertBit e false (countBit0 e r + i.1) < r + n :=
          (insertBit_lt_iff_countBit0 e _ (r + n)).mpr hi
        have hge : r ≤ insertBit e false (countBit0 e r + i.1) := by
          by_contra hlt'
          have hlt'' : insertBit e false (countBit0 e r + i.1) < r := Nat.lt_of_not_ge hlt'
          have := (insertBit_lt_iff_countBit0 e _ r).mp hlt''
          omega
        omega⟩
    | Sum.inr j =>
      ⟨insertBit e true (countBit1 e r + j.1) - r, by
        have hj : countBit1 e r + j.1 < countBit1 e (r + n) := by
          have := j.2; unfold countBit1Interval at this
          have := countBit1_mono e (Nat.le_add_right r n); omega
        have hlt : insertBit e true (countBit1 e r + j.1) < r + n :=
          (insertBit_lt_iff_countBit1 e _ (r + n)).mpr hj
        have hge : r ≤ insertBit e true (countBit1 e r + j.1) := by
          by_contra hlt'
          have hlt'' : insertBit e true (countBit1 e r + j.1) < r := Nat.lt_of_not_ge hlt'
          have := (insertBit_lt_iff_countBit1 e _ r).mp hlt''
          omega
        omega⟩
  invFun := fun u =>
    if hb : (r + u.1).testBit e = false then
      Sum.inl ⟨deleteBit e (r + u.1) - countBit0 e r, by
        have hins : insertBit e false (deleteBit e (r + u.1)) = r + u.1 := by
          simpa [hb] using insertBit_deleteBit e (r + u.1)
        have hlt : deleteBit e (r + u.1) < countBit0 e (r + n) := by
          rw [← insertBit_lt_iff_countBit0, hins]; omega
        have hge : countBit0 e r ≤ deleteBit e (r + u.1) := by
          by_contra hlt'
          have hlt'' : deleteBit e (r + u.1) < countBit0 e r := Nat.lt_of_not_ge hlt'
          have := (insertBit_lt_iff_countBit0 e _ r).mpr hlt''
          rw [hins] at this; omega
        unfold countBit0Interval; omega⟩
    else
      Sum.inr ⟨deleteBit e (r + u.1) - countBit1 e r, by
        have hb' : (r + u.1).testBit e = true := by
          cases h : (r + u.1).testBit e <;> simp_all
        have hins : insertBit e true (deleteBit e (r + u.1)) = r + u.1 := by
          simpa [hb'] using insertBit_deleteBit e (r + u.1)
        have hlt : deleteBit e (r + u.1) < countBit1 e (r + n) := by
          rw [← insertBit_lt_iff_countBit1, hins]; omega
        have hge : countBit1 e r ≤ deleteBit e (r + u.1) := by
          by_contra hlt'
          have hlt'' : deleteBit e (r + u.1) < countBit1 e r := Nat.lt_of_not_ge hlt'
          have := (insertBit_lt_iff_countBit1 e _ r).mpr hlt''
          rw [hins] at this; omega
        unfold countBit1Interval; omega⟩
  left_inv := fun
    | Sum.inl i => by
      have hge : r ≤ insertBit e false (countBit0 e r + i.1) := by
        by_contra hlt'
        have := (insertBit_lt_iff_countBit0 e _ r).mp (Nat.lt_of_not_ge hlt')
        omega
      have hadd : r + (insertBit e false (countBit0 e r + i.1) - r) =
          insertBit e false (countBit0 e r + i.1) := by omega
      simp only [hadd, insertBit_testBit_self, ↓reduceDIte, deleteBit_insertBit,
        Nat.add_sub_cancel_left, Fin.eta]
    | Sum.inr j => by
      have hge : r ≤ insertBit e true (countBit1 e r + j.1) := by
        by_contra hlt'
        have := (insertBit_lt_iff_countBit1 e _ r).mp (Nat.lt_of_not_ge hlt')
        omega
      have hadd : r + (insertBit e true (countBit1 e r + j.1) - r) =
          insertBit e true (countBit1 e r + j.1) := by omega
      simp only [hadd, insertBit_testBit_self, Bool.true_eq_false, ↓reduceDIte, deleteBit_insertBit,
        Nat.add_sub_cancel_left, Fin.eta]
  right_inv := fun u => by
    by_cases hb : (r + u.1).testBit e = false
    · simp only [hb, ↓reduceDIte]
      have hins : insertBit e false (deleteBit e (r + u.1)) = r + u.1 := by
        simpa [hb] using insertBit_deleteBit e (r + u.1)
      have hge : countBit0 e r ≤ deleteBit e (r + u.1) := by
        by_contra hlt'
        have := (insertBit_lt_iff_countBit0 e _ r).mpr (Nat.lt_of_not_ge hlt')
        rw [hins] at this; omega
      ext
      simp only [Nat.add_sub_of_le hge, hins, Nat.add_sub_cancel_left]
    · have hb' : (r + u.1).testBit e = true := by
        cases h : (r + u.1).testBit e <;> simp_all
      simp only [hb]
      have hins : insertBit e true (deleteBit e (r + u.1)) = r + u.1 := by
        simpa [hb'] using insertBit_deleteBit e (r + u.1)
      have hge : countBit1 e r ≤ deleteBit e (r + u.1) := by
        by_contra hlt'
        have := (insertBit_lt_iff_countBit1 e _ r).mpr (Nat.lt_of_not_ge hlt')
        rw [hins] at this; omega
      ext
      change insertBit e true (countBit1 e r + (deleteBit e (r + u.1) - countBit1 e r)) - r = u.1
      rw [Nat.add_sub_of_le hge, hins, Nat.add_sub_cancel_left]

lemma bitSplitEquiv_add_inl (e r n : ℕ) (i : Fin (countBit0Interval e r n)) :
    (bitSplitEquiv e r n (Sum.inl i)).1 + r = insertBit e false (countBit0 e r + i.1) := by
  simp only [bitSplitEquiv, Equiv.coe_fn_mk]
  have hge : r ≤ insertBit e false (countBit0 e r + i.1) := by
    by_contra hlt'
    have := (insertBit_lt_iff_countBit0 e _ r).mp (Nat.lt_of_not_ge hlt')
    omega
  omega

lemma bitSplitEquiv_add_inr (e r n : ℕ) (j : Fin (countBit1Interval e r n)) :
    (bitSplitEquiv e r n (Sum.inr j)).1 + r = insertBit e true (countBit1 e r + j.1) := by
  simp only [bitSplitEquiv, Equiv.coe_fn_mk]
  have hge : r ≤ insertBit e true (countBit1 e r + j.1) := by
    by_contra hlt'
    have := (insertBit_lt_iff_countBit1 e _ r).mp (Nat.lt_of_not_ge hlt')
    omega
  omega

lemma pascalWindow_reindex_bitSplit (e r k n : ℕ) :
    Matrix.reindex (bitSplitEquiv e r n).symm (bitSplitEquiv e r n).symm
        (pascalWindow r (r + (2 * k + 1) * 2 ^ e) n) =
      Matrix.fromBlocks
        (pascalWindow (countBit0 e r) (countBit0 e r + k * 2 ^ e) (countBit0Interval e r n))
        (Matrix.of fun i j =>
          if (insertBit e false (countBit0 e r + i.1) &&&
              insertBit e false (countBit1 e r + (k + 1) * 2 ^ e + j.1)) = 0 then 1 else 0)
        0
        (pascalWindow (countBit1 e r) (countBit1 e r + (k + 1) * 2 ^ e) (countBit1Interval e r n)) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₁₁, pascalWindow, Matrix.of_apply]
      have h1 : (bitSplitEquiv e r n (Sum.inl i)).1 + r = insertBit e false (countBit0 e r + i.1) :=
        bitSplitEquiv_add_inl e r n i
      have h2 : (bitSplitEquiv e r n (Sum.inl j)).1 + (r + (2 * k + 1) * 2 ^ e) =
          insertBit e true (countBit0 e r + j.1 + k * 2 ^ e) := by
        rw [← add_assoc, bitSplitEquiv_add_inl, insertBit_false_add_odd_mul_pow]
      have hcomm1 : countBit0 e r + i.1 = i.1 + countBit0 e r := by omega
      have hcomm2 : countBit0 e r + j.1 + k * 2 ^ e = j.1 + (countBit0 e r + k * 2 ^ e) := by omega
      simp only [h1, h2, insertBit_and_eq_zero_iff, Bool.false_and, true_and, hcomm1, hcomm2]
    | inr j =>
      simp only [Matrix.fromBlocks_apply₁₂, pascalWindow, Matrix.of_apply]
      have h1 : (bitSplitEquiv e r n (Sum.inl i)).1 + r = insertBit e false (countBit0 e r + i.1) :=
        bitSplitEquiv_add_inl e r n i
      have h2 : (bitSplitEquiv e r n (Sum.inr j)).1 + (r + (2 * k + 1) * 2 ^ e) =
          insertBit e false (countBit1 e r + (k + 1) * 2 ^ e + j.1) := by
        rw [← add_assoc, bitSplitEquiv_add_inr, insertBit_true_add_odd_mul_pow]
        congr 1; omega
      simp only [h1, h2]
  | inr i =>
    cases y with
    | inl j =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, pascalWindow, Matrix.of_apply]
      have h1 : (bitSplitEquiv e r n (Sum.inr i)).1 + r = insertBit e true (countBit1 e r + i.1) :=
        bitSplitEquiv_add_inr e r n i
      have h2 : (bitSplitEquiv e r n (Sum.inl j)).1 + (r + (2 * k + 1) * 2 ^ e) =
          insertBit e true (countBit0 e r + j.1 + k * 2 ^ e) := by
        rw [← add_assoc, bitSplitEquiv_add_inl, insertBit_false_add_odd_mul_pow]
      have hne : (insertBit e true (countBit1 e r + i.1) &&&
          insertBit e true (countBit0 e r + j.1 + k * 2 ^ e)) ≠ 0 := by
        rw [ne_eq, insertBit_and_eq_zero_iff]
        simp
      simp only [h1, h2, hne, ↓reduceIte]
    | inr j =>
      simp only [Matrix.fromBlocks_apply₂₂, pascalWindow, Matrix.of_apply]
      have h1 : (bitSplitEquiv e r n (Sum.inr i)).1 + r = insertBit e true (countBit1 e r + i.1) :=
        bitSplitEquiv_add_inr e r n i
      have h2 : (bitSplitEquiv e r n (Sum.inr j)).1 + (r + (2 * k + 1) * 2 ^ e) =
          insertBit e false (countBit1 e r + j.1 + (k + 1) * 2 ^ e) := by
        rw [← add_assoc, bitSplitEquiv_add_inr, insertBit_true_add_odd_mul_pow]
      have hcomm1 : countBit1 e r + i.1 = i.1 + countBit1 e r := by omega
      have hcomm2 : countBit1 e r + j.1 + (k + 1) * 2 ^ e =
          j.1 + (countBit1 e r + (k + 1) * 2 ^ e) := by omega
      simp only [h1, h2, insertBit_and_eq_zero_iff, Bool.and_false, true_and, hcomm1, hcomm2]

/-- Bit-deletion characteristic polynomial factorization for `c = r + (2k + 1) 2^e`. -/
theorem pascalWindow_charpoly_bitDeletion (e r k n : ℕ) :
    (pascalWindow r (r + (2 * k + 1) * 2 ^ e) n).charpoly =
      (pascalWindow (countBit0 e r) (countBit0 e r + k * 2 ^ e) (countBit0Interval e r n)).charpoly *
      (pascalWindow (countBit1 e r) (countBit1 e r + (k + 1) * 2 ^ e) (countBit1Interval e r n)).charpoly := by
  rw [← Matrix.charpoly_reindex (bitSplitEquiv e r n).symm, pascalWindow_reindex_bitSplit]
  unfold Matrix.charpoly
  rw [Matrix.charmatrix_fromBlocks]
  have hzero : -(0 : Matrix (Fin (countBit1Interval e r n)) (Fin (countBit0Interval e r n)) (ZMod 2)).map C = 0 := by
    ext i j; simp
  rw [hzero]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

/-- Bit-deletion determinant factorization for `c = r + (2k + 1) 2^e`. -/
theorem pascalWindow_det_bitDeletion (e r k n : ℕ) :
    (pascalWindow r (r + (2 * k + 1) * 2 ^ e) n).det =
      (pascalWindow (countBit0 e r) (countBit0 e r + k * 2 ^ e) (countBit0Interval e r n)).det *
      (pascalWindow (countBit1 e r) (countBit1 e r + (k + 1) * 2 ^ e) (countBit1Interval e r n)).det := by
  rw [← Matrix.det_reindex_self (bitSplitEquiv e r n).symm, pascalWindow_reindex_bitSplit]
  exact Matrix.det_fromBlocks_zero₂₁ _ _ _

/-- Bit-deletion `GF(4)`-spectrum equivalence for `c = r + (2k + 1) 2^e`. -/
theorem pascalWindow_hasGF4Spectrum_bitDeletion (e r k n : ℕ) :
    HasGF4Spectrum (pascalWindow r (r + (2 * k + 1) * 2 ^ e) n) ↔
      HasGF4Spectrum (pascalWindow (countBit0 e r) (countBit0 e r + k * 2 ^ e) (countBit0Interval e r n)) ∧
      HasGF4Spectrum (pascalWindow (countBit1 e r) (countBit1 e r + (k + 1) * 2 ^ e) (countBit1Interval e r n)) := by
  change IsGF4Poly _ ↔ IsGF4Poly _ ∧ IsGF4Poly _
  rw [pascalWindow_charpoly_bitDeletion]
  exact isGF4Poly_mul_iff (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)

/-- Every positive natural number `d` writes as `(2k + 1) * 2^e`. -/
lemma exists_odd_mul_two_pow {d : ℕ} (hd : 0 < d) :
    ∃ e k : ℕ, d = (2 * k + 1) * 2 ^ e := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hpar : d % 2 = 1
    · exact ⟨0, d / 2, by omega⟩
    · have hpos : 0 < d / 2 := by omega
      have hlt : d / 2 < d := by omega
      obtain ⟨e, k, hk⟩ := ih (d / 2) hlt hpos
      refine ⟨e + 1, k, ?_⟩
      rw [pow_succ]
      have h2 : d = 2 * (d / 2) := by omega
      linarith

end PascalMod2Windows
