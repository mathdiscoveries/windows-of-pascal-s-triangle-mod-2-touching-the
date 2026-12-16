/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalMod2Windows.BitDeletion
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nilpotence Characterization, Hand Example, and Terminal Witnesses (`PascalMod2Windows.Witnesses`)

Generated and checked by AI systems.

Proves:
1. Nilpotence characterization: `HasGF4Spectrum M ↔ ∃ k, (M^4 + M)^k = 0` (and `k = n` suffices).
2. Worked hand example `pascalWindow_hand_example_0_1_3`.
3. Pure-kernel `List Bool` matrix-vector bridge (using only kernel-builtin `% 2` and `/ 2`,
   zero `native_decide`) proving:
   - `HasGF4Spectrum (pascalWindow 2 2 n)` for all `n < 9`, and
   - the three terminal failing witnesses `¬ HasGF4Spectrum (pascalWindow 2 2 9)`,
     `¬ HasGF4Spectrum (pascalWindow 3 3 19)`, and `¬ HasGF4Spectrum (pascalWindow 5 5 13)`
     via explicit coprime annihilator polynomials `q(M) *ᵥ w = 0` with `u * q + v * (X^4 + X) = 1`.
-/

@[expose] public section

namespace PascalMod2Windows

open Polynomial Matrix

/-! ## Section 1: Nilpotence Characterization of `HasGF4Spectrum` -/

lemma mulVec_pow_eigen {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (α : K) (v : Fin n → K)
    (hv : A *ᵥ v = α • v) (r : ℕ) :
    (A ^ r) *ᵥ v = (α ^ r) • v := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm, pow_succ']

lemma hasGF4Spectrum_of_pow_four_add_nilpotent {n k : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hk : (M ^ 4 + M) ^ k = 0) :
    HasGF4Spectrum M := by
  rw [hasGF4Spectrum_iff_roots_in_GF4]
  intro K _ _ α hα
  let f : ZMod 2 →+* K := algebraMap (ZMod 2) K
  let MK : Matrix (Fin n) (Fin n) K := M.map f
  have hchar2 : ∀ x : K, x + x = 0 := by
    intro x
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = f 2 := (map_ofNat f 2).symm
        _ = f 0 := congrArg f (by decide : (2 : ZMod 2) = 0)
        _ = 0 := map_zero f
    calc x + x = (2 : K) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hdet0 : (Matrix.scalar (Fin n) α - MK).det = 0 := by
    have hch_map : MK.charpoly = M.charpoly.map f := by
      change MK.charmatrix.det = (Polynomial.mapRingHom f) M.charmatrix.det
      rw [RingHom.map_det]
      congr 1
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, Matrix.charmatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, map_sub, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_C, MK, Matrix.map_apply]
      · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, map_neg, Polynomial.coe_mapRingHom,
          Polynomial.map_C, MK, Matrix.map_apply]
    have hev : (Polynomial.evalRingHom α) MK.charmatrix.det = 0 := by
      change MK.charpoly.eval α = 0
      rw [hch_map]
      have hα' : (M.charpoly.map f).eval α = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hα
      exact hα'
    rw [RingHom.map_det] at hev
    have hmap : (Polynomial.evalRingHom α).mapMatrix MK.charmatrix =
        Matrix.scalar (Fin n) α - MK := by
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, map_sub, Polynomial.coe_evalRingHom,
          Polynomial.eval_X, Polynomial.eval_C, Matrix.sub_apply, Matrix.scalar_apply]
      · simp only [Matrix.diagonal_apply_ne _ hij, zero_sub, map_neg, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Matrix.sub_apply, Matrix.scalar_apply]
    rwa [hmap] at hev
  have hex : ∃ v : Fin n → K, v ≠ 0 ∧ (Matrix.scalar (Fin n) α - MK) *ᵥ v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  obtain ⟨v, hv_ne, hv_eq⟩ := hex
  have heig : MK *ᵥ v = α • v := by
    have h1 : Matrix.scalar (Fin n) α *ᵥ v - MK *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_eq
    have h2 : Matrix.scalar (Fin n) α *ᵥ v = MK *ᵥ v := sub_eq_zero.mp h1
    ext i
    rw [← h2]
    simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hstep : (MK ^ 4 + MK) *ᵥ v = (α ^ 4 + α) • v := by
    rw [Matrix.add_mulVec, mulVec_pow_eigen MK α v heig 4, heig, add_smul]
  have hpow : ((MK ^ 4 + MK) ^ k) *ᵥ v = ((α ^ 4 + α) ^ k) • v :=
    mulVec_pow_eigen (MK ^ 4 + MK) (α ^ 4 + α) v hstep k
  have hmap_zero : (MK ^ 4 + MK) ^ k = 0 := by
    have hmap_eq : f.mapMatrix ((M ^ 4 + M) ^ k) = (MK ^ 4 + MK) ^ k := by
      simp only [map_pow, map_add]
      rfl
    rw [← hmap_eq, hk, map_zero]
  rw [hmap_zero, Matrix.zero_mulVec] at hpow
  have hsc : (α ^ 4 + α) ^ k = 0 := by
    by_contra hne
    apply hv_ne
    have := congrArg (((α ^ 4 + α) ^ k)⁻¹ • ·) hpow.symm
    simpa [smul_smul, inv_mul_cancel₀ hne] using this
  have hadd0 : α ^ 4 + α = 0 := eq_zero_of_pow_eq_zero hsc
  have := congrArg (· + α) hadd0
  simpa [add_assoc, hchar2] using this

lemma pow_four_add_pow_eq_zero_of_hasGF4Spectrum {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : HasGF4Spectrum M) :
    (M ^ 4 + M) ^ n = 0 := by
  rcases hM with ⟨a, b, d, hch⟩
  have hdeg : a + b + 2 * d = n := by
    have hdn : M.charpoly.natDegree = n := by
      simp [Matrix.charpoly_natDegree_eq_dim]
    rw [hch] at hdn
    have hm0 : (X : (ZMod 2)[X]).Monic := monic_X
    have hm1 : (X + 1 : (ZMod 2)[X]).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
    have hm2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := isGF4Poly_monic isGF4Poly_quad
    have hd0 : (X : (ZMod 2)[X]).natDegree = 1 := Polynomial.natDegree_X
    have hd1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    have hd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    rw [((hm0.pow a).mul (hm1.pow b)).natDegree_mul (hm2.pow d),
      (hm0.pow a).natDegree_mul (hm1.pow b),
      hm0.natDegree_pow, hm1.natDegree_pow, hm2.natDegree_pow, hd0, hd1, hd2] at hdn
    omega
  have hdvd : M.charpoly ∣ (X ^ 4 + X : (ZMod 2)[X]) ^ n := by
    rw [hch, zmod2_X4_add_X_factor, mul_pow, mul_pow]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
      (pow_dvd_pow _ (by omega))
  rcases hdvd with ⟨q, hq⟩
  have haev := congrArg (Polynomial.aeval M) hq
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul] at haev
  simpa using haev

/-- Coprime annihilator refutation: if `q(M) *ᵥ w = 0` for `w ≠ 0` and
`u * q + v * (X^4 + X) = 1` over `(ZMod 2)[X]`, then `¬ HasGF4Spectrum M`. -/
lemma not_hasGF4Spectrum_of_coprime_annihilator {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)}
    (q u v : (ZMod 2)[X])
    (hbez : u * q + v * (X ^ 4 + X) = 1)
    (w : Fin n → ZMod 2) (hw : w ≠ 0)
    (hann : (Polynomial.aeval M q) *ᵥ w = 0) :
    ¬ HasGF4Spectrum M := by
  intro hgf4
  have hnil : (M ^ 4 + M) ^ n = 0 := pow_four_add_pow_eq_zero_of_hasGF4Spectrum hgf4
  have hstep : (Polynomial.aeval M (v * (X ^ 4 + X))) *ᵥ w = w := by
    have h1 := congrArg (fun p => (Polynomial.aeval M p) *ᵥ w) hbez
    simp only [map_add, map_mul, map_one, Matrix.one_mulVec, Matrix.add_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, hann, Matrix.mulVec_zero, zero_add] at h1
    simpa [map_mul] using h1
  have hpow : ∀ k : ℕ, (Polynomial.aeval M ((v * (X ^ 4 + X)) ^ k)) *ᵥ w = w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, hstep, ih]
  have hn := hpow n
  simp only [mul_pow, map_mul, map_pow, map_add, Polynomial.aeval_X, hnil, Matrix.mul_zero,
    Matrix.zero_mulVec] at hn
  exact hw hn.symm

/-! ## Section 2: Worked Hand Example `M_{0,1}(3)` -/

/-- Worked hand example `M_{0,1}(3)`: explicit `3 × 3` matrix and charpoly `(X + 1)(X^2 + X + 1)`. -/
theorem pascalWindow_hand_example_0_1_3 :
    pascalWindow 0 1 3 = !![1, 1, 1; 0, 1, 0; 1, 0, 0] ∧
      (pascalWindow 0 1 3).charpoly = (X + 1) * (X ^ 2 + X + 1) := by
  have hmat : pascalWindow 0 1 3 = !![1, 1, 1; 0, 1, 0; 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨hmat, ?_⟩
  rw [hmat]
  unfold Matrix.charpoly
  have hcm : (!![1, 1, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) (ZMod 2)).charmatrix =
      !![X + 1, 1, 1; 0, X + 1, 0; 1, 0, X] := by
    ext i j
    rw [zmod2_charmatrix_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
  rw [hcm, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
    zero_mul, mul_zero, add_zero, zmod2_poly_sub_eq_add]
  have h1 : (X + 1 : (ZMod 2)[X]) * (X + 1) * X + 1 * (X + 1) * 1 =
      X ^ 3 + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
  have h2 : (X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) =
      X ^ 3 + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
  rw [h1, h2]

/-! ## Section 3: Pure-Kernel `List Bool` Matrix-Vector Bridge -/

/-- Pure-kernel `k`-bit disjointness test for `a < 2 ^ k` (uses only kernel-builtin `% 2` and `/ 2`). -/
def disjointBits : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, a, b => !(a % 2 == 1 && b % 2 == 1) && disjointBits k (a / 2) (b / 2)

lemma nat_and_eq_zero_iff_mod_div (a b : ℕ) :
    (a &&& b) = 0 ↔ (a % 2 &&& b % 2) = 0 ∧ (a / 2 &&& b / 2) = 0 := by
  constructor
  · intro h
    constructor
    · have hb := congrArg (·.testBit 0) h
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at hb
      have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
      rcases Bool.and_eq_false_iff.mp hb with ha0 | hb0
      · have : a % 2 = 0 := by simp at ha0; omega
        rw [this, Nat.zero_and]
      · have : b % 2 = 0 := by simp at hb0; omega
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
      by_cases ha1 : a % 2 = 1
      · have hb0 : b % 2 ≠ 1 := by
          intro hb1; rw [ha1, hb1] at h1; exact absurd h1 (by decide)
        simp [hb0]
      · simp [ha1]
    | succ k =>
      have hb := congrArg (·.testBit k) h2
      simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_div_two] at hb ⊢
      exact hb

lemma disjointBits_eq_true_iff (k a b : ℕ) (ha : a < 2 ^ k) :
    disjointBits k a b = true ↔ (a &&& b) = 0 := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    simp [disjointBits]
  | succ k ih =>
    have hdiv : a / 2 < 2 ^ k := by rw [pow_succ] at ha; omega
    simp only [disjointBits, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ih (a / 2) (b / 2) hdiv, nat_and_eq_zero_iff_mod_div a b]
    have ha2 : a % 2 < 2 := Nat.mod_lt a (by omega)
    have hb2 : b % 2 < 2 := Nat.mod_lt b (by omega)
    constructor
    · rintro ⟨hbit, hrest⟩
      refine ⟨?_, hrest⟩
      rcases hbit with ha0 | hb0
      · have : a % 2 = 0 := by omega
        rw [this, Nat.zero_and]
      · have : b % 2 = 0 := by omega
        rw [this, Nat.and_zero]
    · rintro ⟨hbit, hrest⟩
      refine ⟨?_, hrest⟩
      interval_cases (a % 2) <;> interval_cases (b % 2) <;> simp_all

lemma bool_to_zmod2_xor (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- Decode a `List Bool` into a vector `Fin n → ZMod 2`. -/
def vecOfList (n : ℕ) (l : List Bool) : Fin n → ZMod 2 :=
  fun i => if l.getD i.1 false then 1 else 0

/-- Dot product of two `List Bool`s over `ZMod 2`. -/
def dotBool : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (dotBool as bs)

/-- Row `i` of `pascalWindow r c n` as a `List Bool` using `k`-bit `disjointBits`. -/
def pascalRowB (k r c n i : ℕ) : List Bool :=
  (List.range n).map fun j => disjointBits k (i + r) (j + c)

/-- Full `n × n` matrix `pascalWindow r c n` as `List (List Bool)`. -/
def pascalMatB (k r c n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => pascalRowB k r c n i

/-- Matrix-vector product of `rows : List (List Bool)` with `v : List Bool`. -/
def mulVecB (rows : List (List Bool)) (v : List Bool) : List Bool :=
  rows.map fun row => dotBool row v

/-- Componentwise XOR of two `List Bool`s. -/
def xorVecB : List Bool → List Bool → List Bool
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => xor a b :: xorVecB as bs

lemma dotBool_eq_sum (as bs : List Bool) (hlen : as.length = bs.length) :
    (if dotBool as bs then (1 : ZMod 2) else 0) =
      ∑ j : Fin as.length,
        (if as.getD j.1 false then (1 : ZMod 2) else 0) * (if bs.getD j.1 false then 1 else 0) := by
  induction as generalizing bs with
  | nil => simp [dotBool]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      rw [dotBool, bool_to_zmod2_xor, ih bs hlen']
      simp only [List.length_cons, Fin.sum_univ_succ, List.getD_cons_zero, List.getD_cons_succ,
        Fin.val_zero, Fin.val_succ]
      congr 1
      cases a <;> cases b <;> decide

lemma vecOfList_xorVecB {n : ℕ} (u v : List Bool) (hu : u.length = n) (hv : v.length = n) :
    vecOfList n (xorVecB u v) = vecOfList n u + vecOfList n v := by
  ext i
  have hgen : ∀ (a b : List Bool) (t : ℕ), t < a.length → a.length = b.length →
      (xorVecB a b).getD t false = xor (a.getD t false) (b.getD t false) := by
    intro a
    induction a with
    | nil => intro b t ht; simp at ht
    | cons x xs ih =>
      intro b t ht hlen
      cases b with
      | nil => simp at hlen
      | cons y ys =>
        cases t with
        | zero => simp [xorVecB]
        | succ t =>
          simp only [xorVecB, List.getD_cons_succ]
          exact ih ys t (by simpa using ht) (by simpa using hlen)
  simp only [Pi.add_apply, vecOfList]
  rw [hgen u v i.1 (by omega) (by omega), bool_to_zmod2_xor]

lemma length_xorVecB (u v : List Bool) (h : u.length = v.length) :
    (xorVecB u v).length = u.length := by
  induction u generalizing v with
  | nil => simp [xorVecB]
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [xorVecB, List.length_cons]
      exact congrArg Nat.succ (ih ys (by simpa using h))

lemma length_mulVecB (k r c n : ℕ) (v : List Bool) :
    (mulVecB (pascalMatB k r c n) v).length = n := by
  simp [mulVecB, pascalMatB]

lemma vecOfList_mulVecB {k r c n : ℕ} (hbound : n + r ≤ 2 ^ k)
    (v : List Bool) (hv : v.length = n) :
    vecOfList n (mulVecB (pascalMatB k r c n) v) = pascalWindow r c n *ᵥ vecOfList n v := by
  ext i
  simp only [vecOfList, mulVecB, pascalMatB, Matrix.mulVec, dotProduct, pascalWindow, Matrix.of_apply]
  have hget : (((List.range n).map fun idx => pascalRowB k r c n idx).map fun row => dotBool row v).getD i.1 false =
      dotBool (pascalRowB k r c n i.1) v := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2,
      Option.map_some, Option.getD_some]
  simp only [hget]
  have hrow_len : (pascalRowB k r c n i.1).length = n := by simp [pascalRowB]
  rw [dotBool_eq_sum (pascalRowB k r c n i.1) v (by omega)]
  have hsum_cast : (∑ j : Fin (pascalRowB k r c n i.1).length,
      (if (pascalRowB k r c n i.1).getD j.1 false then (1 : ZMod 2) else 0) *
      (if v.getD j.1 false then 1 else 0)) =
      ∑ j : Fin n,
        (if (pascalRowB k r c n i.1).getD j.1 false then (1 : ZMod 2) else 0) *
        (if v.getD j.1 false then 1 else 0) := by
    refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
    · intro b _; exact ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; rfl
  rw [hsum_cast]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hrow_j : (pascalRowB k r c n i.1).getD j.1 false = disjointBits k (i.1 + r) (j.1 + c) := by
    rw [pascalRowB, List.getD_eq_getElem?_getD]
    have hlt : j.1 < ((List.range n).map (fun x => disjointBits k (i.1 + r) (x + c))).length := by
      simp [j.2]
    rw [List.getElem?_eq_getElem hlt]
    simp
  rw [hrow_j]
  have hbi : i.1 + r < 2 ^ k := by omega
  by_cases h0 : ((i.1 + r) &&& (j.1 + c)) = 0
  · have ht : disjointBits k (i.1 + r) (j.1 + c) = true := (disjointBits_eq_true_iff k _ _ hbi).mpr h0
    simp [h0, ht]
  · have hf : disjointBits k (i.1 + r) (j.1 + c) = false := by
      cases h : disjointBits k (i.1 + r) (j.1 + c)
      · rfl
      · exact absurd ((disjointBits_eq_true_iff k _ _ hbi).mp h) h0
    simp [h0, hf]

/-! ## Section 4: Polynomial Evaluation and Nilpotence Bridges over `List Bool` -/

/-- Polynomial over `ZMod 2` from low-to-high boolean coefficient list. -/
noncomputable def polyOfBools : List Bool → (ZMod 2)[X]
  | [] => 0
  | b :: bs => (if b then 1 else 0) + X * polyOfBools bs

/-- Evaluate `polyOfBools cs` at `rows` applied to vector `cur`. -/
def evalPolyVecB (rows : List (List Bool)) (n : ℕ) : List Bool → List Bool → List Bool
  | [], _ => List.replicate n false
  | b :: bs, cur =>
    let rest := evalPolyVecB rows n bs (mulVecB rows cur)
    if b then xorVecB cur rest else rest

lemma length_evalPolyVecB (k r c n : ℕ) (cs cur : List Bool) (hcur : cur.length = n) :
    (evalPolyVecB (pascalMatB k r c n) n cs cur).length = n := by
  induction cs generalizing cur with
  | nil => simp [evalPolyVecB]
  | cons b bs ih =>
    simp only [evalPolyVecB]
    have hrest : (evalPolyVecB (pascalMatB k r c n) n bs (mulVecB (pascalMatB k r c n) cur)).length = n :=
      ih _ (length_mulVecB k r c n cur)
    cases b
    · simpa using hrest
    · simp only [↓reduceIte]
      rw [length_xorVecB _ _ (by omega), hcur]

lemma vecOfList_evalPolyVecB {k r c n : ℕ} (hbound : n + r ≤ 2 ^ k)
    (cs cur : List Bool) (hcur : cur.length = n) :
    vecOfList n (evalPolyVecB (pascalMatB k r c n) n cs cur) =
      (Polynomial.aeval (pascalWindow r c n) (polyOfBools cs)) *ᵥ vecOfList n cur := by
  induction cs generalizing cur with
  | nil =>
    simp only [evalPolyVecB, polyOfBools, map_zero, Matrix.zero_mulVec]
    ext i
    simp [vecOfList]
  | cons b bs ih =>
    simp only [evalPolyVecB, polyOfBools, map_add, map_mul, Polynomial.aeval_X, Matrix.add_mulVec]
    have hcomm : pascalWindow r c n * Polynomial.aeval (pascalWindow r c n) (polyOfBools bs) =
        Polynomial.aeval (pascalWindow r c n) (polyOfBools bs) * pascalWindow r c n := by
      calc pascalWindow r c n * Polynomial.aeval (pascalWindow r c n) (polyOfBools bs)
          = Polynomial.aeval (pascalWindow r c n) (X * polyOfBools bs) := by
              rw [map_mul, Polynomial.aeval_X]
        _ = Polynomial.aeval (pascalWindow r c n) (polyOfBools bs * X) := by rw [mul_comm]
        _ = Polynomial.aeval (pascalWindow r c n) (polyOfBools bs) * pascalWindow r c n := by
              rw [map_mul, Polynomial.aeval_X]
    have hrest_eq :
        vecOfList n (evalPolyVecB (pascalMatB k r c n) n bs (mulVecB (pascalMatB k r c n) cur)) =
          (pascalWindow r c n * Polynomial.aeval (pascalWindow r c n) (polyOfBools bs)) *ᵥ
            vecOfList n cur := by
      rw [ih _ (length_mulVecB k r c n cur), vecOfList_mulVecB hbound cur hcur,
        Matrix.mulVec_mulVec, hcomm]
    have hrest_len : (evalPolyVecB (pascalMatB k r c n) n bs (mulVecB (pascalMatB k r c n) cur)).length = n :=
      length_evalPolyVecB k r c n bs _ (length_mulVecB k r c n cur)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_zero, Matrix.zero_mulVec, zero_add]
      exact hrest_eq
    · simp only [↓reduceIte, map_one, Matrix.one_mulVec]
      rw [vecOfList_xorVecB cur _ hcur hrest_len, hrest_eq]

lemma vecOfList_replicate_false (n : ℕ) : vecOfList n (List.replicate n false) = 0 := by
  ext i; simp [vecOfList]

lemma not_hasGF4Spectrum_of_poly_witness {k r c n : ℕ} (hbound : n + r ≤ 2 ^ k)
    (cs : List Bool) (u v : (ZMod 2)[X])
    (hbez : u * polyOfBools cs + v * (X ^ 4 + X) = 1)
    (w : List Bool) (hwlen : w.length = n)
    (i : Fin n) (hwi : w.getD i.1 false = true)
    (hzero : evalPolyVecB (pascalMatB k r c n) n cs w = List.replicate n false) :
    ¬ HasGF4Spectrum (pascalWindow r c n) := by
  apply not_hasGF4Spectrum_of_coprime_annihilator (polyOfBools cs) u v hbez (vecOfList n w)
  · intro h0
    have hi := congrFun h0 i
    simp only [vecOfList, Pi.zero_apply] at hi
    rw [hwi] at hi
    exact absurd hi (by decide)
  · rw [← vecOfList_evalPolyVecB hbound cs w hwlen, hzero, vecOfList_replicate_false]

/-- One step `(M^4 + M) *ᵥ v` on `List Bool`. -/
def stepGF4B (rows : List (List Bool)) (v : List Bool) : List Bool :=
  let v1 := mulVecB rows v
  let v2 := mulVecB rows v1
  let v3 := mulVecB rows v2
  let v4 := mulVecB rows v3
  xorVecB v4 v1

/-- `steps`-fold iteration of `stepGF4B`. -/
def iterStepB (rows : List (List Bool)) : ℕ → List Bool → List Bool
  | 0, v => v
  | s + 1, v => iterStepB rows s (stepGF4B rows v)

/-- Standard `j`-th basis vector of length `n` as `List Bool`. -/
def basisList (n j : ℕ) : List Bool :=
  (List.range n).map fun t => decide (t = j)

/-- Pure-kernel check that `(M^4 + M)^steps` kills every basis vector. -/
def allBasisZeroB (k r c n steps : ℕ) : Bool :=
  let rows := pascalMatB k r c n
  let z := List.replicate n false
  (List.range n).all fun j => iterStepB rows steps (basisList n j) == z

lemma length_stepGF4B (k r c n : ℕ) (v : List Bool) :
    (stepGF4B (pascalMatB k r c n) v).length = n := by
  unfold stepGF4B
  rw [length_xorVecB _ _ (by rw [length_mulVecB, length_mulVecB]), length_mulVecB]

lemma vecOfList_stepGF4B {k r c n : ℕ} (hbound : n + r ≤ 2 ^ k)
    (v : List Bool) (hv : v.length = n) :
    vecOfList n (stepGF4B (pascalMatB k r c n) v) =
      ((pascalWindow r c n) ^ 4 + pascalWindow r c n) *ᵥ vecOfList n v := by
  unfold stepGF4B
  rw [vecOfList_xorVecB _ _ (length_mulVecB k r c n _) (length_mulVecB k r c n _)]
  rw [vecOfList_mulVecB hbound _ (length_mulVecB k r c n _),
    vecOfList_mulVecB hbound _ (length_mulVecB k r c n _),
    vecOfList_mulVecB hbound _ (length_mulVecB k r c n _),
    vecOfList_mulVecB hbound v hv]
  rw [Matrix.add_mulVec]
  congr 1
  simp only [pow_succ', pow_zero, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]

lemma vecOfList_iterStepB {k r c n : ℕ} (hbound : n + r ≤ 2 ^ k)
    (steps : ℕ) (v : List Bool) (hv : v.length = n) :
    vecOfList n (iterStepB (pascalMatB k r c n) steps v) =
      (((pascalWindow r c n) ^ 4 + pascalWindow r c n) ^ steps) *ᵥ vecOfList n v := by
  induction steps generalizing v with
  | zero => simp [iterStepB]
  | succ s ih =>
    rw [iterStepB, ih _ (length_stepGF4B k r c n v), vecOfList_stepGF4B hbound v hv,
      pow_succ ((pascalWindow r c n) ^ 4 + pascalWindow r c n) s, Matrix.mulVec_mulVec]

lemma iterStepB_add (rows : List (List Bool)) (a b : ℕ) (v : List Bool) :
    iterStepB rows (a + b) v = iterStepB rows b (iterStepB rows a v) := by
  induction a generalizing v with
  | zero => simp [iterStepB]
  | succ a ih =>
    rw [Nat.succ_add, iterStepB, iterStepB, ih]

lemma hasGF4Spectrum_of_basisZero_fin {k r c n steps : ℕ} (hbound : n + r ≤ 2 ^ k)
    (hall : ∀ j : Fin n, iterStepB (pascalMatB k r c n) steps (basisList n j.1) = List.replicate n false) :
    HasGF4Spectrum (pascalWindow r c n) := by
  apply hasGF4Spectrum_of_pow_four_add_nilpotent (k := steps)
  ext i j
  have hbasis : Pi.single j (1 : ZMod 2) = vecOfList n (basisList n j.1) := by
    ext t
    simp only [vecOfList, basisList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range t.2, Option.map_some, Option.getD_some]
    by_cases htj : t = j
    · subst htj; simp
    · have hne : t.1 ≠ j.1 := fun h => htj (Fin.ext h)
      simp [Pi.single_eq_of_ne htj, hne]
  have hcol : ((((pascalWindow r c n) ^ 4 + pascalWindow r c n) ^ steps) *ᵥ Pi.single j 1) i =
      (((pascalWindow r c n) ^ 4 + pascalWindow r c n) ^ steps) i j := by
    simp [Matrix.mulVec_single]
  have hblen : (basisList n j.1).length = n := by simp [basisList]
  rw [← hcol, hbasis, ← vecOfList_iterStepB hbound steps _ hblen, hall j, vecOfList_replicate_false]
  rfl

lemma hasGF4Spectrum_of_allBasisZeroB {k r c n steps : ℕ} (hbound : n + r ≤ 2 ^ k)
    (hok : allBasisZeroB k r c n steps = true) :
    HasGF4Spectrum (pascalWindow r c n) := by
  apply hasGF4Spectrum_of_basisZero_fin hbound
  intro j
  have hall : ∀ x ∈ List.range n,
      iterStepB (pascalMatB k r c n) steps (basisList n x) = List.replicate n false := by
    simpa [allBasisZeroB, List.all_eq_true] using hok
  exact hall j.1 (List.mem_range.mpr j.2)

/-! ## Section 5: The Three Terminal Failing Witnesses and `(2, 2)` for `n < 9` -/

theorem not_hasGF4Spectrum_2_2_9 : ¬ HasGF4Spectrum (pascalWindow 2 2 9) := by
  refine not_hasGF4Spectrum_of_poly_witness (k := 4) (by decide)
    [true, false, true, true]
    (X ^ 3 + X + 1) (X ^ 2 + X + 1) ?_
    [true, true, true, true, false, false, true, false, true] (by decide)
    ⟨0, by decide⟩ (by decide) (by decide)
  have hpoly : polyOfBools [true, false, true, true] = X ^ 3 + X ^ 2 + 1 := by
    simp only [polyOfBools, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]; ring
  rw [hpoly]
  have hexp : (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 3 + X ^ 2 + 1) +
      (X ^ 2 + X + 1) * (X ^ 4 + X) =
      (X ^ 6 + X ^ 6) + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) +
      ((X ^ 3 + X ^ 3) + (X ^ 3 + X ^ 3)) + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
  rw [hexp]
  simp only [zmod2_poly_add_self, add_zero, zero_add]

theorem not_hasGF4Spectrum_5_5_13 : ¬ HasGF4Spectrum (pascalWindow 5 5 13) := by
  refine not_hasGF4Spectrum_of_poly_witness (k := 5) (by decide)
    [true, true, false, true]
    (X ^ 3 + X ^ 2 + 1) (X ^ 2 + X + 1) ?_
    [false, true, false, true, true, false, true, true, true, true, true, true, true] (by decide)
    ⟨1, by decide⟩ (by decide) (by decide)
  have hpoly : polyOfBools [true, true, false, true] = X ^ 3 + X + 1 := by
    simp only [polyOfBools, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]; ring
  rw [hpoly]
  have hexp : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]) * (X ^ 3 + X + 1) +
      (X ^ 2 + X + 1) * (X ^ 4 + X) =
      (X ^ 6 + X ^ 6) + (X ^ 5 + X ^ 5) + (X ^ 4 + X ^ 4) +
      ((X ^ 3 + X ^ 3) + (X ^ 3 + X ^ 3)) + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
  rw [hexp]
  simp only [zmod2_poly_add_self, add_zero, zero_add]

theorem not_hasGF4Spectrum_3_3_19 : ¬ HasGF4Spectrum (pascalWindow 3 3 19) := by
  let M := pascalWindow 3 3 19
  let rows := pascalMatB 5 3 3 19
  let w0 : List Bool := [false, true, false, true, false, true, false, false, false, true, true, false,
    true, true, true, false, false, true, true]
  let w1 : List Bool := [true, true, false, true, false, false, false, true, true, false, true, false,
    true, false, false, false, true, true, true]
  let w2 : List Bool := [false, false, true, false, false, false, true, true, false, false, false, false,
    false, true, true, false, true, true, true]
  let w3 : List Bool := [false, true, false, true, true, false, false, true, false, true, true, false,
    true, true, true, false, false, false, true]
  let w4 : List Bool := [true, true, false, false, true, false, true, false, false, false, true, false,
    true, true, false, true, false, true, true]
  let w5 : List Bool := [true, false, false, false, true, true, false, false, true, true, false, true,
    true, false, true, true, true, false, false]
  let w6 : List Bool := [false, false, false, false, true, true, true, true, false, false, true, true,
    false, true, true, false, false, true, true]
  let w7 : List Bool := [true, true, true, false, false, true, false, false, false, false, true, false,
    true, false, true, true, true, true, false]
  have hbound : 19 + 3 ≤ 2 ^ 5 := by decide
  have hm1 : mulVecB rows w0 = w1 := by decide
  have hm2 : mulVecB rows w1 = w2 := by decide
  have hm3 : mulVecB rows w2 = w3 := by decide
  have hm4 : mulVecB rows w3 = w4 := by decide
  have hm5 : mulVecB rows w4 = w5 := by decide
  have hm6 : mulVecB rows w5 = w6 := by decide
  have hm7 : mulVecB rows w6 = w7 := by decide
  have hsum : xorVecB (xorVecB (xorVecB (xorVecB w7 w4) w3) w2) w0 = List.replicate 19 false := by decide
  have hv1 : M *ᵥ vecOfList 19 w0 = vecOfList 19 w1 := by
    rw [← vecOfList_mulVecB hbound w0 (by decide), hm1]
  have hv2 : M ^ 2 *ᵥ vecOfList 19 w0 = vecOfList 19 w2 := by
    rw [sq, ← Matrix.mulVec_mulVec, hv1, ← vecOfList_mulVecB hbound w1 (by decide), hm2]
  have hv3 : M ^ 3 *ᵥ vecOfList 19 w0 = vecOfList 19 w3 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv2, ← vecOfList_mulVecB hbound w2 (by decide), hm3]
  have hv4 : M ^ 4 *ᵥ vecOfList 19 w0 = vecOfList 19 w4 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv3, ← vecOfList_mulVecB hbound w3 (by decide), hm4]
  have hv5 : M ^ 5 *ᵥ vecOfList 19 w0 = vecOfList 19 w5 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv4, ← vecOfList_mulVecB hbound w4 (by decide), hm5]
  have hv6 : M ^ 6 *ᵥ vecOfList 19 w0 = vecOfList 19 w6 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv5, ← vecOfList_mulVecB hbound w5 (by decide), hm6]
  have hv7 : M ^ 7 *ᵥ vecOfList 19 w0 = vecOfList 19 w7 := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hv6, ← vecOfList_mulVecB hbound w6 (by decide), hm7]
  apply not_hasGF4Spectrum_of_coprime_annihilator
    (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + 1)
    (X ^ 3 + X + 1)
    (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)
    ?_ (vecOfList 19 w0)
  · intro h0
    have hi := congrFun h0 ⟨1, by decide⟩
    simp [vecOfList, w0] at hi
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one, Matrix.add_mulVec, Matrix.one_mulVec]
    rw [hv7, hv4, hv3, hv2]
    rw [← vecOfList_xorVecB w7 w4 (by decide) (by decide),
      ← vecOfList_xorVecB _ w3 (by decide) (by decide),
      ← vecOfList_xorVecB _ w2 (by decide) (by decide),
      ← vecOfList_xorVecB _ w0 (by decide) (by decide),
      hsum, vecOfList_replicate_false]
  · have hexp : (X ^ 3 + X + 1 : (ZMod 2)[X]) * (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + 1) +
        (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) * (X ^ 4 + X) =
        (X ^ 10 + X ^ 10) + (X ^ 8 + X ^ 8) + ((X ^ 7 + X ^ 7) + (X ^ 7 + X ^ 7)) +
        (X ^ 6 + X ^ 6) + ((X ^ 5 + X ^ 5) + (X ^ 5 + X ^ 5)) +
        ((X ^ 4 + X ^ 4) + (X ^ 4 + X ^ 4)) + ((X ^ 3 + X ^ 3) + (X ^ 3 + X ^ 3)) +
        (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
    rw [hexp]
    simp only [zmod2_poly_add_self, add_zero, zero_add]

theorem hasGF4Spectrum_2_2_of_lt_nine {n : ℕ} (hn : n < 9) :
    HasGF4Spectrum (pascalWindow 2 2 n) := by
  interval_cases n
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 1) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 1) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 1) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 3) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 2) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 2) (by decide) (by decide)
  · exact hasGF4Spectrum_of_allBasisZeroB (k := 4) (steps := 2) (by decide) (by decide)
  · apply hasGF4Spectrum_of_basisZero_fin (k := 4) (steps := 3) (by decide)
    let rows := pascalMatB 4 2 2 7
    let m7 : List Bool := [false, false, false, false, true, true, false]
    have h0 : iterStepB rows 2 (basisList 7 0) = List.replicate 7 false := by decide
    have h1 : iterStepB rows 2 (basisList 7 1) = List.replicate 7 false := by decide
    have h2 : iterStepB rows 2 (basisList 7 2) = List.replicate 7 false := by decide
    have h3 : iterStepB rows 2 (basisList 7 3) = List.replicate 7 false := by decide
    have h4 : iterStepB rows 2 (basisList 7 4) = m7 := by decide
    have h5 : iterStepB rows 2 (basisList 7 5) = m7 := by decide
    have h6 : iterStepB rows 2 (basisList 7 6) = List.replicate 7 false := by decide
    have hz : iterStepB rows 1 (List.replicate 7 false) = List.replicate 7 false := by decide
    have hm : iterStepB rows 1 m7 = List.replicate 7 false := by decide
    intro j
    rw [show (3 : ℕ) = 2 + 1 by rfl, iterStepB_add]
    fin_cases j
    · rw [h0, hz]
    · rw [h1, hz]
    · rw [h2, hz]
    · rw [h3, hz]
    · rw [h4, hm]
    · rw [h5, hm]
    · rw [h6, hz]
  · apply hasGF4Spectrum_of_basisZero_fin (k := 4) (steps := 4) (by decide)
    let rows := pascalMatB 4 2 2 8
    let mA : List Bool := [false, true, false, true, false, true, false, true]
    let mB : List Bool := [true, true, true, true, true, true, true, true]
    let mC : List Bool := [false, true, false, true, false, false, false, false]
    let mD : List Bool := [true, true, true, true, false, false, false, false]
    have h0 : iterStepB rows 2 (basisList 8 0) = mA := by decide
    have h1 : iterStepB rows 2 (basisList 8 1) = mB := by decide
    have h2 : iterStepB rows 2 (basisList 8 2) = mA := by decide
    have h3 : iterStepB rows 2 (basisList 8 3) = mB := by decide
    have h4 : iterStepB rows 2 (basisList 8 4) = mC := by decide
    have h5 : iterStepB rows 2 (basisList 8 5) = mD := by decide
    have h6 : iterStepB rows 2 (basisList 8 6) = mC := by decide
    have h7 : iterStepB rows 2 (basisList 8 7) = mD := by decide
    have hzA : iterStepB rows 2 mA = List.replicate 8 false := by decide
    have hzB : iterStepB rows 2 mB = List.replicate 8 false := by decide
    have hzC : iterStepB rows 2 mC = List.replicate 8 false := by decide
    have hzD : iterStepB rows 2 mD = List.replicate 8 false := by decide
    intro j
    rw [show (4 : ℕ) = 2 + 2 by rfl, iterStepB_add]
    fin_cases j
    · rw [h0, hzA]
    · rw [h1, hzB]
    · rw [h2, hzA]
    · rw [h3, hzB]
    · rw [h4, hzC]
    · rw [h5, hzD]
    · rw [h6, hzC]
    · rw [h7, hzD]

end PascalMod2Windows
