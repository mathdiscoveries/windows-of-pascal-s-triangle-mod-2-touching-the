/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalMod2Windows

/-!
# Definition Sanity and Hypothesis-Satisfiability Witnesses (`PascalMod2Windows.Sanity`)

Generated and checked by AI systems.

Calibrates all 3 public definitions (`pascalWindow`, `HasGF4Spectrum`,
`IsGoodOffsetPair`) on affirmative and negative examples derived from the proved library
and supplies explicit hypothesis-satisfiability witnesses and binder-inhabitation checks
for every binder-bearing theorem in `comparator.json`.
-/

@[expose] public section

open PascalMod2Windows Polynomial

/-! ## Section 1: Affirmative and Negative Calibration of Public Definitions -/

/-- `pascalWindow` affirmative: entry `(0, 0)` of `M_{0,1}(3)` equals `1`. -/
theorem sanity_pascalWindow_pos : pascalWindow 0 1 3 0 0 = 1 := by
  decide

/-- `pascalWindow` negative: entry `(1, 0)` of `M_{0,1}(3)` does not equal `1`. -/
theorem sanity_pascalWindow_neg : pascalWindow 0 1 3 1 0 ≠ 1 := by
  decide

/-- `HasGF4Spectrum` affirmative: `M_{0,1}(3)` has spectrum in `GF(4)`. -/
theorem sanity_hasGF4Spectrum_pos : HasGF4Spectrum (pascalWindow 0 1 3) :=
  pascalWindow_boundary_hasGF4Spectrum 0 1 3 (Or.inl (by omega))

/-- `HasGF4Spectrum` negative: `M_{2,2}(9)` does not have spectrum in `GF(4)`. -/
theorem sanity_hasGF4Spectrum_neg : ¬ HasGF4Spectrum (pascalWindow 2 2 9) :=
  not_hasGF4Spectrum_2_2_9

/-- `IsGoodOffsetPair` affirmative: `(0, 5)`, `(1, 4)`, `(2, 3)`, and `(3, 6)` are good pairs. -/
theorem sanity_isGoodOffsetPair_pos :
    IsGoodOffsetPair 0 5 ∧
    IsGoodOffsetPair 1 4 ∧
    IsGoodOffsetPair 2 3 ∧
    IsGoodOffsetPair 3 6 :=
  ⟨Or.inl (by decide), Or.inl (by decide),
    Or.inr (Or.inl ⟨by decide, ⟨1, by decide⟩⟩),
    Or.inr (Or.inr ⟨by decide, by decide⟩)⟩

/-- `IsGoodOffsetPair` negative: `(2, 2)` is not a good offset pair. -/
theorem sanity_isGoodOffsetPair_neg : ¬ IsGoodOffsetPair 2 2 := by
  rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
  · exact absurd h (by decide)
  · rw [Nat.odd_iff] at hodd; exact absurd hodd (by decide)
  · exact absurd h (by decide)

/-- `IsGoodOffsetPair` negative (row 3): `(3, 4)` is not a good offset pair. -/
theorem sanity_isGoodOffsetPair_neg_3_4 : ¬ IsGoodOffsetPair 3 4 := by
  rintro (h | ⟨h, _⟩ | ⟨_, hmod⟩)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd hmod (by decide)

/-! ## Section 2: Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks -/

theorem sanity_pascalWindow_entry_eq_one_iff_choose_odd_nonvacuous :
    ∃ (_r _c n : ℕ) (_i _j : Fin n), True :=
  ⟨0, 1, 3, 0, 0, trivial⟩

theorem sanity_hasGF4Spectrum_iff_roots_in_GF4_nonvacuous :
    ∃ (n : ℕ) (_M : Matrix (Fin n) (Fin n) (ZMod 2)), True :=
  ⟨3, pascalWindow 0 1 3, trivial⟩

theorem sanity_pascalWindow_zero_zero_hasGF4Spectrum_nonvacuous :
    ∃ _n : ℕ, True :=
  ⟨3, trivial⟩

theorem sanity_pascalWindow_boundary_hasGF4Spectrum_nonvacuous :
    ∃ (r c _n : ℕ) (_ : r ≤ 1 ∨ c ≤ 1), True :=
  ⟨0, 1, 3, Or.inl (by omega), trivial⟩

theorem sanity_pascalWindow_zero_edge_det_and_nilpotent_nonvacuous :
    ∃ (r c _n : ℕ) (_ : r = 0 ∨ c = 0), True :=
  ⟨0, 1, 3, Or.inl rfl, trivial⟩

theorem sanity_pascalWindow_classification_iff_nonvacuous :
    ∃ (_r _c : ℕ), True :=
  ⟨2, 3, trivial⟩

theorem sanity_pascalWindow_worst_case_delay_upper_nonvacuous :
    ∃ (j r c : ℕ) (_ : 1 ≤ j) (_ : ¬ IsGoodOffsetPair r c) (_ : r ≤ 2 ^ j) (_ : c ≤ 2 ^ j), True :=
  ⟨1, 2, 2, le_rfl, sanity_isGoodOffsetPair_neg, by decide, by decide, trivial⟩

theorem sanity_pascalWindow_worst_case_delay_sharp_nonvacuous :
    ∃ (j r c : ℕ) (_ : 1 ≤ j) (_ : (r = 2 ∧ c = 2 ^ j) ∨ (r = 2 ^ j ∧ c = 2)), True :=
  ⟨1, 2, 2, le_rfl, Or.inl ⟨rfl, by decide⟩, trivial⟩
