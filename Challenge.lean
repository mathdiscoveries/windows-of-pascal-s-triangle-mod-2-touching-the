/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Palomar Challenge Specification: Pascal Mod-2 Windows and `GF(4)` Spectrum
Generated and checked by AI systems. All 9 compared theorems match `PascalMod2Windows` verbatim. -/

@[expose] public section

namespace PascalMod2Windows

open Polynomial

/-- The `n × n` Pascal mod-2 window with corner `(r, c)`: entry `(i, j)` is `1` iff `(i + r) &&& (j + c) = 0`. -/
def pascalWindow (r c n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if ((i.1 + r) &&& (j.1 + c)) = 0 then 1 else 0

/-- A square matrix over `ZMod 2` has spectrum in `GF(4)` iff its charpoly is `X^a (X+1)^b (X^2+X+1)^d`. -/
def HasGF4Spectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∃ a b d : ℕ, M.charpoly = X ^ a * (X + 1) ^ b * (X ^ 2 + X + 1) ^ d

/-- Symmetric classification of offset pairs `(r, c)` whose Pascal mod-2 windows stay in `GF(4)` for all `n ≥ 1`. -/
def IsGoodOffsetPair (r c : ℕ) : Prop :=
  min r c ≤ 1 ∨ (min r c = 2 ∧ Odd (max r c)) ∨ (min r c = 3 ∧ max r c % 4 = 2)

/-- Lucas mod-2 equivalence: entry `(i, j)` of `pascalWindow r c n` is `1` iff `C(i+j+r+c, i+r)` is odd. -/
theorem pascalWindow_entry_eq_one_iff_choose_odd (r c n : ℕ) (i j : Fin n) :
    pascalWindow r c n i j = 1 ↔ Odd (Nat.choose (i.1 + j.1 + r + c) (i.1 + r)) := by sorry

/-- Algebraic characterization: `HasGF4Spectrum M` iff every eigenvalue in every field extension lies in `GF(4)`. -/
theorem hasGF4Spectrum_iff_roots_in_GF4 {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    HasGF4Spectrum M ↔
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (α : K),
        Polynomial.aeval α M.charpoly = 0 → α ^ 4 = α := by sorry

/-- Unshifted corner `(0, 0)` (unshifted splitting consequence of Bacher–Chapman 2004, Thm 1.4): every `M_{0,0}(n)` has spectrum in `GF(4)`. -/
theorem pascalWindow_zero_zero_hasGF4Spectrum (n : ℕ) :
    HasGF4Spectrum (pascalWindow 0 0 n) := by sorry

/-- Boundary theorem: if `r ≤ 1` or `c ≤ 1`, then `pascalWindow r c n` has spectrum in `GF(4)` for all `n`. -/
theorem pascalWindow_boundary_hasGF4Spectrum (r c n : ℕ) (h : r ≤ 1 ∨ c ≤ 1) :
    HasGF4Spectrum (pascalWindow r c n) := by sorry

/-- Zero-edge invertibility and nilpotence: if `r = 0` or `c = 0`, `det M = 1` and `(1 + M^3)^n = 0`. -/
theorem pascalWindow_zero_edge_det_and_nilpotent (r c n : ℕ) (h : r = 0 ∨ c = 0) :
    (pascalWindow r c n).det = 1 ∧ (1 + (pascalWindow r c n) ^ 3) ^ n = 0 := by sorry

/-- Worked hand example `M_{0,1}(3)`: explicit `3 × 3` matrix and charpoly `(X + 1)(X^2 + X + 1)`. -/
theorem pascalWindow_hand_example_0_1_3 :
    pascalWindow 0 1 3 = !![1, 1, 1; 0, 1, 0; 1, 0, 0] ∧
      (pascalWindow 0 1 3).charpoly = (X + 1) * (X ^ 2 + X + 1) := by sorry

/-- Complete offset classification: `M_{r,c}(n)` has `GF(4)` spectrum for all `n ≥ 1` iff `IsGoodOffsetPair r c`. -/
theorem pascalWindow_classification_iff (r c : ℕ) :
    (∀ n : ℕ, 1 ≤ n → HasGF4Spectrum (pascalWindow r c n)) ↔ IsGoodOffsetPair r c := by sorry

/-- Dyadic worst-case delay upper bound: every bad pair in `[0, 2^j]^2` (`j ≥ 1`) fails by size `5 * 2^j - 1`. -/
theorem pascalWindow_worst_case_delay_upper (j r c : ℕ) (hj : 1 ≤ j)
    (hbad : ¬ IsGoodOffsetPair r c) (hr : r ≤ 2 ^ j) (hc : c ≤ 2 ^ j) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 * 2 ^ j - 1 ∧ ¬ HasGF4Spectrum (pascalWindow r c n) := by sorry

/-- Sharpness of `5 * 2^j - 1` on `[0, 2^j]^2` (for integers `j ≥ 1`): `(2, 2^j)` and `(2^j, 2)` pass for all `1 ≤ n < 5 * 2^j - 1` and fail at `5 * 2^j - 1`. -/
theorem pascalWindow_worst_case_delay_sharp (j r c : ℕ) (hj : 1 ≤ j)
    (hrc : (r = 2 ∧ c = 2 ^ j) ∨ (r = 2 ^ j ∧ c = 2)) :
    (∀ n : ℕ, 1 ≤ n → n < 5 * 2 ^ j - 1 → HasGF4Spectrum (pascalWindow r c n)) ∧
      ¬ HasGF4Spectrum (pascalWindow r c (5 * 2 ^ j - 1)) := by sorry

end PascalMod2Windows
