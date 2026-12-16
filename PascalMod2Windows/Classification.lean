/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalMod2Windows.Bordering
public import PascalMod2Windows.Witnesses

/-!
# Complete Offset Classification and Exact `5 * 2^j - 1` Delay Bound on `[0, 2^j]^2` (`j ≥ 1`) (`PascalMod2Windows.Classification`)

Generated and checked by AI systems.

Proves:
1. Complete offset classification `pascalWindow_classification_iff`.
2. Dyadic worst-case delay upper bound `pascalWindow_worst_case_delay_upper` on `[0, 2^j]^2` (`j ≥ 1`).
3. Sharpness of `5 * 2^j - 1` on `[0, 2^j]^2` (for `j ≥ 1`) at `(2, 2^j)` and `(2^j, 2)`: `pascalWindow_worst_case_delay_sharp`.
-/

@[expose] public section

namespace PascalMod2Windows

open Polynomial Matrix

/-! ## Section 1: Positive Sporadic Classes and Symmetry of `IsGoodOffsetPair` -/

lemma isGoodOffsetPair_comm (r c : ℕ) : IsGoodOffsetPair r c ↔ IsGoodOffsetPair c r := by
  simp only [IsGoodOffsetPair, min_comm, max_comm]

lemma isGoodOffsetPair_of_le {r c : ℕ} (hrc : r ≤ c) :
    IsGoodOffsetPair r c ↔ r ≤ 1 ∨ (r = 2 ∧ Odd c) ∨ (r = 3 ∧ c % 4 = 2) := by
  simp only [IsGoodOffsetPair, min_eq_left hrc, max_eq_right hrc]

lemma countBit0_two (e : ℕ) : countBit0 e 2 = if e = 0 then 1 else 2 := by
  cases e with
  | zero => simp [countBit0]
  | succ e =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold countBit0
    have hpow : 2 ≤ 2 ^ (e + 1) := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hlt : 2 < 2 * 2 ^ (e + 1) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.min_eq_left hpow]

lemma countBit1_two (e : ℕ) : countBit1 e 2 = if e = 0 then 1 else 0 := by
  have hsum := countBit0_add_countBit1 e 2
  rw [countBit0_two] at hsum
  cases e <;> simp at hsum ⊢ <;> omega

lemma countBit0_three (e : ℕ) : countBit0 e 3 = if e ≤ 1 then 2 else 3 := by
  match e with
  | 0 => simp [countBit0]
  | 1 => simp [countBit0]
  | e + 2 =>
    have hnot : ¬ (e + 2 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    unfold countBit0
    have hpow : 4 ≤ 2 ^ (e + 2) := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]; omega
    have hlt : 3 < 2 * 2 ^ (e + 2) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.min_eq_left (by omega)]

lemma countBit1_three (e : ℕ) : countBit1 e 3 = if e ≤ 1 then 1 else 0 := by
  have hsum := countBit0_add_countBit1 e 3
  rw [countBit0_three] at hsum
  by_cases h : e ≤ 1 <;> simp [h] at hsum ⊢ <;> omega

lemma pascalWindow_row_two_odd_hasGF4Spectrum {c : ℕ} (hodd : Odd c) (n : ℕ) :
    HasGF4Spectrum (pascalWindow 2 c n) := by
  by_cases hc : c < 2
  · exact pascalWindow_boundary_hasGF4Spectrum 2 c n (Or.inr (by omega))
  · rcases hodd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hceq : 2 * m + 1 = 2 + (2 * (m - 1) + 1) * 2 ^ 0 := by omega
    rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, countBit0_two, countBit1_two]
    simp only [↓reduceIte]
    exact ⟨pascalWindow_boundary_hasGF4Spectrum _ _ _ (Or.inl le_rfl),
           pascalWindow_boundary_hasGF4Spectrum _ _ _ (Or.inl le_rfl)⟩

lemma pascalWindow_row_three_mod4_hasGF4Spectrum {c : ℕ} (hmod : c % 4 = 2) (n : ℕ) :
    HasGF4Spectrum (pascalWindow 3 c n) := by
  by_cases hc : c < 3
  · have hc2 : c = 2 := by omega
    subst hc2
    rw [hasGF4Spectrum_comm]
    exact pascalWindow_row_two_odd_hasGF4Spectrum ⟨1, by omega⟩ n
  · have hm : 1 ≤ c / 4 := by omega
    have hceq : c = 3 + (2 * (2 * (c / 4) - 1) + 1) * 2 ^ 0 := by omega
    rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, countBit0_three, countBit1_three]
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, mul_one]
    exact ⟨pascalWindow_row_two_odd_hasGF4Spectrum ⟨c / 4, by omega⟩ _,
           pascalWindow_boundary_hasGF4Spectrum _ _ _ (Or.inl le_rfl)⟩

lemma pascalWindow_good_hasGF4Spectrum {r c : ℕ} (hgood : IsGoodOffsetPair r c) (n : ℕ) :
    HasGF4Spectrum (pascalWindow r c n) := by
  wlog hrc : r ≤ c generalizing r c
  · rw [hasGF4Spectrum_comm]
    exact this ((isGoodOffsetPair_comm r c).mp hgood) (by omega)
  rw [isGoodOffsetPair_of_le hrc] at hgood
  rcases hgood with hr | ⟨rfl, hodd⟩ | ⟨rfl, hmod⟩
  · exact pascalWindow_boundary_hasGF4Spectrum r c n (Or.inl hr)
  · exact pascalWindow_row_two_odd_hasGF4Spectrum hodd n
  · exact pascalWindow_row_three_mod4_hasGF4Spectrum hmod n

/-! ## Section 2: Bit-Deletion Child Bounds and Negative Descent -/

lemma countBit0_ge_countBit1 (e r : ℕ) : countBit1 e r ≤ countBit0 e r := by
  rw [countBit1_eq]
  unfold countBit0
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hmod : r % (2 * 2 ^ e) < 2 * 2 ^ e := Nat.mod_lt r (by omega)
  omega

lemma countBit0_ge_four_of_ge_seven (e r : ℕ) (hr : 7 ≤ r) : 4 ≤ countBit0 e r := by
  have h1 := countBit0_add_countBit1 e r
  have h2 := countBit0_ge_countBit1 e r
  omega

lemma countBit0_four (e : ℕ) : countBit0 e 4 = if e ≤ 1 then 2 else 4 := by
  match e with
  | 0 => simp [countBit0]
  | 1 => simp [countBit0]
  | e + 2 =>
    have hnot : ¬ (e + 2 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    unfold countBit0
    have hpow : 4 ≤ 2 ^ (e + 2) := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]; omega
    have hlt : 4 < 2 * 2 ^ (e + 2) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.min_eq_left hpow]

lemma countBit0_five (e : ℕ) : countBit0 e 5 = if e ≤ 1 then 3 else if e = 2 then 4 else 5 := by
  match e with
  | 0 => simp [countBit0]
  | 1 => simp [countBit0]
  | 2 => simp [countBit0]
  | e + 3 =>
    have h1 : ¬ (e + 3 ≤ 1) := by omega
    have h2 : e + 3 ≠ 2 := by omega
    simp only [h1, h2, ↓reduceIte]
    unfold countBit0
    have hpow : 8 ≤ 2 ^ (e + 3) := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [pow_succ, pow_succ, pow_succ]; omega
    have hlt : 5 < 2 * 2 ^ (e + 3) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.min_eq_left (by omega)]

lemma countBit0_six (e : ℕ) : countBit0 e 6 = if e = 0 then 3 else if e ≤ 2 then 4 else 6 := by
  match e with
  | 0 => simp [countBit0]
  | 1 => simp [countBit0]
  | 2 => simp [countBit0]
  | e + 3 =>
    have h1 : e + 3 ≠ 0 := by omega
    have h2 : ¬ (e + 3 ≤ 2) := by omega
    simp only [h1, h2, ↓reduceIte]
    unfold countBit0
    have hpow : 8 ≤ 2 ^ (e + 3) := by
      have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      rw [pow_succ, pow_succ, pow_succ]; omega
    have hlt : 6 < 2 * 2 ^ (e + 3) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_mul, zero_add, Nat.min_eq_left (by omega)]

/-- For any bad unequal pair `(r, r + (2k + 1) 2^e)` with `2 ≤ r`, at least one bit-deletion child is bad. -/
lemma bad_child_of_bad_unequal {e r k : ℕ} (hr : 2 ≤ r)
    (hbad : ¬ IsGoodOffsetPair r (r + (2 * k + 1) * 2 ^ e)) :
    ¬ IsGoodOffsetPair (countBit0 e r) (countBit0 e r + k * 2 ^ e) ∨
      ¬ IsGoodOffsetPair (countBit1 e r) (countBit1 e r + (k + 1) * 2 ^ e) := by
  have hle1 : countBit0 e r ≤ countBit0 e r + k * 2 ^ e := Nat.le_add_right _ _
  have hle2 : countBit1 e r ≤ countBit1 e r + (k + 1) * 2 ^ e := Nat.le_add_right _ _
  rw [isGoodOffsetPair_of_le hle1, isGoodOffsetPair_of_le hle2]
  rw [isGoodOffsetPair_of_le (Nat.le_add_right r _)] at hbad
  by_cases hr7 : 7 ≤ r
  · left
    have ha := countBit0_ge_four_of_ge_seven e r hr7
    omega
  · interval_cases r
    · -- r = 2
      cases e with
      | zero =>
        exfalso; apply hbad
        right; left; exact ⟨rfl, ⟨k + 1, by simp; omega⟩⟩
      | succ e =>
        left
        rw [countBit0_two]; simp only [Nat.succ_ne_zero, ↓reduceIte]
        have heven : ¬ Odd (2 + k * 2 ^ (e + 1)) := by
          have h2 : 2 + k * 2 ^ (e + 1) = 2 * (1 + k * 2 ^ e) := by rw [pow_succ]; ring
          rw [h2, Nat.odd_iff]; omega
        rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
        · omega
        · exact heven hodd
        · omega
    · -- r = 3
      match e with
      | 0 =>
        left
        rw [countBit0_three]; simp only [Nat.zero_le, ↓reduceIte, pow_zero, mul_one]
        have hk_even : k % 2 = 0 := by
          by_contra hodd
          apply hbad; right; right; exact ⟨rfl, by omega⟩
        rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
        · omega
        · rw [Nat.odd_iff] at hodd; omega
        · omega
      | 1 =>
        left
        rw [countBit0_three]; simp only [le_refl, ↓reduceIte, pow_one]
        rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
        · omega
        · rw [Nat.odd_iff] at hodd; omega
        · omega
      | e + 2 =>
        left
        rw [countBit0_three]; simp only [show ¬ (e + 2 ≤ 1) by omega, ↓reduceIte]
        have h4 : 4 ∣ 2 ^ (e + 2) := by
          rw [pow_succ, pow_succ]; exact ⟨2 ^ e, by ring⟩
        rcases h4 with ⟨t, ht⟩
        rw [ht]
        have h3 : 3 + k * (4 * t) = 4 * (k * t) + 3 := by ring
        rw [h3]
        rintro (h | ⟨h, _⟩ | ⟨_, hmod⟩) <;> omega
    · -- r = 4
      match e with
      | 0 =>
        have ha : countBit0 0 4 = 2 := by rw [countBit0_four]; simp
        have hb : countBit1 0 4 = 2 := by
          have := countBit0_add_countBit1 0 4; rw [ha] at this; omega
        rw [ha, hb]; simp only [pow_zero, mul_one]
        by_cases hk : k % 2 = 0
        · left
          rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
          · omega
          · rw [Nat.odd_iff] at hodd; omega
          · omega
        · right
          rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
          · omega
          · rw [Nat.odd_iff] at hodd; omega
          · omega
      | 1 =>
        left
        rw [countBit0_four]; simp only [le_refl, ↓reduceIte, pow_one]
        rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
        · omega
        · rw [Nat.odd_iff] at hodd; omega
        · omega
      | e + 2 =>
        left
        rw [countBit0_four]; simp only [show ¬ (e + 2 ≤ 1) by omega, ↓reduceIte]
        omega
    · -- r = 5
      match e with
      | 0 =>
        have ha : countBit0 0 5 = 3 := by rw [countBit0_five]; simp
        have hb : countBit1 0 5 = 2 := by
          have := countBit0_add_countBit1 0 5; rw [ha] at this; omega
        rw [ha, hb]; simp only [pow_zero, mul_one]
        by_cases hk : k % 2 = 0
        · left
          rintro (h | ⟨h, _⟩ | ⟨_, hmod⟩) <;> omega
        · right
          rintro (h | ⟨_, hodd⟩ | ⟨h, _⟩)
          · omega
          · rw [Nat.odd_iff] at hodd; omega
          · omega
      | 1 =>
        left
        rw [countBit0_five]; simp only [le_refl, ↓reduceIte, pow_one]
        rintro (h | ⟨h, _⟩ | ⟨_, hmod⟩) <;> omega
      | e + 2 =>
        left
        have ha : 4 ≤ countBit0 (e + 2) 5 := by
          rw [countBit0_five]
          by_cases h2 : e = 0 <;> simp [h2]
        omega
    · -- r = 6
      match e with
      | 0 =>
        have ha : countBit0 0 6 = 3 := by rw [countBit0_six]; simp
        have hb : countBit1 0 6 = 3 := by
          have := countBit0_add_countBit1 0 6; rw [ha] at this; omega
        rw [ha, hb]; simp only [pow_zero, mul_one]
        by_cases hmod : (3 + k) % 4 = 2
        · right; rintro (h | ⟨h, _⟩ | ⟨_, hm⟩) <;> omega
        · left; rintro (h | ⟨h, _⟩ | ⟨_, hm⟩) <;> omega
      | e + 1 =>
        left
        have ha : 4 ≤ countBit0 (e + 1) 6 := by
          rw [countBit0_six]
          by_cases h2 : e + 1 ≤ 2 <;> simp [h2]
        omega

/-- Both bit-deletion children of `(r, r + (2k + 1) 2^e) ≤ 2 * q'` lie in `[0, q']^2` when `2^e ≤ q'`. -/
lemma bitDeletion_children_le_half {e r k j : ℕ}
    (hej : e ≤ j) (hc : r + (2 * k + 1) * 2 ^ e ≤ 2 ^ (j + 1)) :
    countBit0 e r + k * 2 ^ e ≤ 2 ^ j ∧ countBit1 e r + (k + 1) * 2 ^ e ≤ 2 ^ j := by
  have hh : 0 < 2 ^ e := Nat.two_pow_pos e
  have hpow : 2 ^ j = 2 ^ e * 2 ^ (j - e) := by
    rw [← pow_add]; congr 1; omega
  set t := 2 ^ (j - e)
  have h2q : 2 ^ (j + 1) = (2 * 2 ^ e) * t := by
    rw [pow_succ, hpow]; ring
  set p := r / (2 * 2 ^ e)
  set rem := r % (2 * 2 ^ e)
  have hr_eq : r = (2 * 2 ^ e) * p + rem := (Nat.div_add_mod r (2 * 2 ^ e)).symm
  have hrem : rem < 2 * 2 ^ e := Nat.mod_lt r (by omega)
  have hc' : (2 * 2 ^ e) * (p + k) + rem + 2 ^ e ≤ (2 * 2 ^ e) * t := by
    have : r + (2 * k + 1) * 2 ^ e = (2 * 2 ^ e) * (p + k) + rem + 2 ^ e := by
      rw [hr_eq]; ring
    linarith
  have ha_eq : countBit0 e r = p * 2 ^ e + min rem (2 ^ e) := rfl
  have hb_eq : countBit1 e r = p * 2 ^ e + (rem - 2 ^ e) := countBit1_eq e r
  rw [ha_eq, hb_eq, hpow]
  constructor
  · by_cases hrem0 : rem = 0
    · rw [hrem0, Nat.min_eq_left (Nat.zero_le _), add_zero]
      have hlt : (2 * 2 ^ e) * (p + k) < (2 * 2 ^ e) * t := by linarith
      have hpkt : p + k < t := (Nat.mul_lt_mul_left (by omega : 0 < 2 * 2 ^ e)).mp hlt
      have : (p + k) * 2 ^ e ≤ t * 2 ^ e := Nat.mul_le_mul_right _ hpkt.le
      linarith
    · have hlt : (2 * 2 ^ e) * (p + k) < (2 * 2 ^ e) * t := by linarith
      have hpkt : p + k + 1 ≤ t := (Nat.mul_lt_mul_left (by omega : 0 < 2 * 2 ^ e)).mp hlt
      have hmul : (p + k + 1) * 2 ^ e ≤ 2 ^ e * t := by
        rw [mul_comm (2 ^ e)]; exact Nat.mul_le_mul_right _ hpkt
      have hmin : min rem (2 ^ e) ≤ 2 ^ e := min_le_right _ _
      linarith
  · by_cases hrem_lt : rem < 2 ^ e
    · have hsub : rem - 2 ^ e = 0 := by omega
      rw [hsub, add_zero]
      have hlt : (2 * 2 ^ e) * (p + k) < (2 * 2 ^ e) * t := by linarith
      have hpkt : p + k + 1 ≤ t := (Nat.mul_lt_mul_left (by omega : 0 < 2 * 2 ^ e)).mp hlt
      have hmul : (p + k + 1) * 2 ^ e ≤ 2 ^ e * t := by
        rw [mul_comm (2 ^ e)]; exact Nat.mul_le_mul_right _ hpkt
      linarith
    · by_cases hrem_eq : rem = 2 ^ e
      · rw [hrem_eq, Nat.sub_self, add_zero]
        have hle : (2 * 2 ^ e) * (p + k + 1) ≤ (2 * 2 ^ e) * t := by linarith
        have hpkt : p + k + 1 ≤ t := Nat.le_of_mul_le_mul_left hle (by omega : 0 < 2 * 2 ^ e)
        have hmul : (p + k + 1) * 2 ^ e ≤ 2 ^ e * t := by
          rw [mul_comm (2 ^ e)]; exact Nat.mul_le_mul_right _ hpkt
        linarith
      · have hrem_gt : 2 ^ e < rem := by omega
        have hrem_sub : rem - 2 ^ e < 2 ^ e := by omega
        have hlt : (2 * 2 ^ e) * (p + k + 1) < (2 * 2 ^ e) * t := by linarith
        have hpkt : p + k + 2 ≤ t := (Nat.mul_lt_mul_left (by omega : 0 < 2 * 2 ^ e)).mp hlt
        have hmul : (p + k + 2) * 2 ^ e ≤ 2 ^ e * t := by
          rw [mul_comm (2 ^ e)]; exact Nat.mul_le_mul_right _ hpkt
        linarith

lemma countBit0_add_mul_period (e r t : ℕ) :
    countBit0 e (r + t * (2 * 2 ^ e)) = countBit0 e r + t * 2 ^ e := by
  unfold countBit0
  have hh : 0 < 2 * 2 ^ e := by have := Nat.two_pow_pos e; omega
  rw [Nat.add_mul_div_right r t hh, Nat.add_mul_mod_self_right]
  ring

lemma countBit1_add_mul_period (e r t : ℕ) :
    countBit1 e (r + t * (2 * 2 ^ e)) = countBit1 e r + t * 2 ^ e := by
  have h1 := countBit0_add_countBit1 e (r + t * (2 * 2 ^ e))
  have h2 := countBit0_add_countBit1 e r
  rw [countBit0_add_mul_period] at h1
  have hmul : t * (2 * 2 ^ e) = 2 * (t * 2 ^ e) := by ring
  linarith

lemma countBit0Interval_ge_half {e r j : ℕ} (hej : e ≤ j) :
    5 * 2 ^ j - 1 ≤ countBit0Interval e r (5 * 2 ^ (j + 1) - 1) := by
  have hpow : 5 * 2 ^ (j + 1) = (5 * 2 ^ (j - e)) * (2 * 2 ^ e) := by
    have : 2 ^ j = 2 ^ e * 2 ^ (j - e) := by rw [← pow_add]; congr 1; omega
    rw [pow_succ, this]; ring
  have hfull : countBit0Interval e r (5 * 2 ^ (j + 1)) = 5 * 2 ^ j := by
    unfold countBit0Interval
    rw [hpow, countBit0_add_mul_period]
    have hmul : (5 * 2 ^ (j - e)) * 2 ^ e = 5 * 2 ^ j := by
      have : 2 ^ j = 2 ^ e * 2 ^ (j - e) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    omega
  have hpos : 1 ≤ 5 * 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow; omega
  have hstep : countBit0Interval e r (5 * 2 ^ (j + 1)) ≤
      countBit0Interval e r (5 * 2 ^ (j + 1) - 1) + 1 := by
    unfold countBit0Interval
    have h1 : r + 5 * 2 ^ (j + 1) = (r + (5 * 2 ^ (j + 1) - 1)) + 1 := by omega
    rw [h1, countBit0_succ]
    have hle := countBit0_mono e (Nat.le_add_right r (5 * 2 ^ (j + 1) - 1))
    cases (r + (5 * 2 ^ (j + 1) - 1)).testBit e
    · simp; omega
    · simp
  omega

lemma countBit1Interval_ge_half {e r j : ℕ} (hej : e ≤ j) :
    5 * 2 ^ j - 1 ≤ countBit1Interval e r (5 * 2 ^ (j + 1) - 1) := by
  have hpow : 5 * 2 ^ (j + 1) = (5 * 2 ^ (j - e)) * (2 * 2 ^ e) := by
    have : 2 ^ j = 2 ^ e * 2 ^ (j - e) := by rw [← pow_add]; congr 1; omega
    rw [pow_succ, this]; ring
  have hfull : countBit1Interval e r (5 * 2 ^ (j + 1)) = 5 * 2 ^ j := by
    unfold countBit1Interval
    rw [hpow, countBit1_add_mul_period]
    have hmul : (5 * 2 ^ (j - e)) * 2 ^ e = 5 * 2 ^ j := by
      have : 2 ^ j = 2 ^ e * 2 ^ (j - e) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    omega
  have hpos : 1 ≤ 5 * 2 ^ (j + 1) := by
    have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow; omega
  have hstep : countBit1Interval e r (5 * 2 ^ (j + 1)) ≤
      countBit1Interval e r (5 * 2 ^ (j + 1) - 1) + 1 := by
    unfold countBit1Interval
    have h1 : r + 5 * 2 ^ (j + 1) = (r + (5 * 2 ^ (j + 1) - 1)) + 1 := by omega
    rw [h1, countBit1_succ]
    have hle := countBit1_mono e (Nat.le_add_right r (5 * 2 ^ (j + 1) - 1))
    cases (r + (5 * 2 ^ (j + 1) - 1)).testBit e
    · simp
    · simp; omega
  omega

/-- Discrete intermediate value theorem for step-≤-1 functions starting at 0. -/
lemma exists_eq_of_step_le_one (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hstep : ∀ n, f (n + 1) ≤ f n + 1) {N m : ℕ} (hm : m ≤ f N) :
    ∃ n ≤ N, f n = m := by
  induction N with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ N ih =>
    by_cases hle : m ≤ f N
    · obtain ⟨n, hn, hfn⟩ := ih hle
      exact ⟨n, by omega, hfn⟩
    · have hstepN := hstep N
      have heq : f (N + 1) = m := by omega
      exact ⟨N + 1, le_rfl, heq⟩

lemma countBit0Interval_zero (e r : ℕ) : countBit0Interval e r 0 = 0 := by
  simp [countBit0Interval]

lemma countBit1Interval_zero (e r : ℕ) : countBit1Interval e r 0 = 0 := by
  simp [countBit1Interval]

lemma countBit0Interval_succ_le (e r n : ℕ) :
    countBit0Interval e r (n + 1) ≤ countBit0Interval e r n + 1 := by
  unfold countBit0Interval
  rw [← add_assoc, countBit0_succ]
  have hle := countBit0_mono e (Nat.le_add_right r n)
  cases (r + n).testBit e
  · simp; omega
  · simp

lemma countBit1Interval_succ_le (e r n : ℕ) :
    countBit1Interval e r (n + 1) ≤ countBit1Interval e r n + 1 := by
  unfold countBit1Interval
  rw [← add_assoc, countBit1_succ]
  have hle := countBit1_mono e (Nat.le_add_right r n)
  cases (r + n).testBit e
  · simp
  · simp; omega

/-! ## Section 3: Worst-Case Delay Upper Bound and Complete Classification -/

/-- Dyadic worst-case delay upper bound: every bad pair in `[0, 2^j]^2` (`j ≥ 1`) fails by size `5 * 2^j - 1`. -/
theorem pascalWindow_worst_case_delay_upper (j r c : ℕ) (hj : 1 ≤ j)
    (hbad : ¬ IsGoodOffsetPair r c) (hr : r ≤ 2 ^ j) (hc : c ≤ 2 ^ j) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 5 * 2 ^ j - 1 ∧ ¬ HasGF4Spectrum (pascalWindow r c n) := by
  induction j generalizing r c with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have hr2 : r = 2 ∧ c = 2 := by
        norm_num at hr hc
        by_contra hne
        apply hbad
        simp only [IsGoodOffsetPair]
        left; omega
      rcases hr2 with ⟨rfl, rfl⟩
      exact ⟨9, by omega, by decide, not_hasGF4Spectrum_2_2_9⟩
    · have hj1 : 1 ≤ j := by omega
      wlog hrc : r ≤ c generalizing r c
      · obtain ⟨n, hn1, hn2, hnf⟩ := this c r ((not_iff_not.mpr (isGoodOffsetPair_comm r c)).mp hbad)
          hc hr (by omega)
        exact ⟨n, hn1, hn2, fun h => hnf ((hasGF4Spectrum_comm c r n).mpr h)⟩
      have hr2 : 2 ≤ r := by
        by_contra hlt
        apply hbad
        rw [isGoodOffsetPair_of_le hrc]; left; omega
      by_cases heq : r = c
      · subst heq
        by_cases h2 : r = 2
        · subst h2
          have hq : 4 ≤ 2 ^ (j + 1) := by
            have : 2 ≤ 2 ^ j := by
              calc 2 = 2 ^ 1 := by simp
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
            rw [pow_succ]; omega
          exact ⟨9, by omega, by omega, not_hasGF4Spectrum_2_2_9⟩
        · by_cases h3 : r = 3
          · subst h3
            have hq : 4 ≤ 2 ^ (j + 1) := by
              have : 2 ≤ 2 ^ j := by
                calc 2 = 2 ^ 1 := by simp
                  _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
              rw [pow_succ]; omega
            exact ⟨19, by omega, by omega, not_hasGF4Spectrum_3_3_19⟩
          · by_cases h5 : r = 5
            · subst h5
              have hq : 8 ≤ 2 ^ (j + 1) := by
                have hj2 : 2 ≤ j := by
                  by_contra hlt
                  have hj1' : j = 1 := by omega
                  subst hj1'; norm_num at hr
                calc 8 = 2 ^ 3 := by decide
                  _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              exact ⟨13, by omega, by omega, not_hasGF4Spectrum_5_5_13⟩
            · rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
              · have hs_eq : r = 2 * s := by omega
                have hs2 : 2 ≤ s := by omega
                have hs_le : s ≤ 2 ^ j := by rw [pow_succ] at hr; omega
                have hs_bad : ¬ IsGoodOffsetPair s s := by
                  rw [isGoodOffsetPair_of_le le_rfl]
                  rintro (h | ⟨rfl, hodd⟩ | ⟨rfl, hmod⟩)
                  · omega
                  · rw [Nat.odd_iff] at hodd; omega
                  · omega
                obtain ⟨m, hm1, hm2, hmf⟩ := ih s s hj1 hs_bad hs_le hs_le
                refine ⟨2 * m, by omega, ?_, ?_⟩
                · rw [pow_succ]; omega
                · rw [hs_eq, pascalWindow_even_diag_hasGF4Spectrum_iff]; exact hmf
              · have hs_eq : r = 2 * s + 1 := by omega
                have hs3 : 3 ≤ s := by omega
                have hs_le1 : s ≤ 2 ^ j := by rw [pow_succ] at hr; omega
                have hs_le2 : s + 1 ≤ 2 ^ j := by rw [pow_succ] at hr; omega
                have hs_bad : ¬ IsGoodOffsetPair s (s + 1) := by
                  rw [isGoodOffsetPair_of_le (Nat.le_succ s)]
                  rintro (h | ⟨h, _⟩ | ⟨rfl, hmod⟩) <;> omega
                obtain ⟨m, hm1, hm2, hmf⟩ := ih s (s + 1) hj1 hs_bad hs_le1 hs_le2
                refine ⟨2 * m, by omega, ?_, ?_⟩
                · rw [pow_succ]; omega
                · intro hgf4
                  apply hmf
                  rw [hs_eq] at hgf4
                  change IsGF4Poly _ at hgf4
                  rw [pascalWindow_odd_diag_charpoly, sq,
                    isGF4Poly_mul_iff (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)] at hgf4
                  exact hgf4.1
      · have hlt : r < c := by omega
        obtain ⟨e, k, hck⟩ := exists_odd_mul_two_pow (by omega : 0 < c - r)
        have hceq : c = r + (2 * k + 1) * 2 ^ e := by omega
        have hej : e ≤ j := by
          by_contra hgt
          have hge : 2 ^ (j + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : 2 ^ e ≤ (2 * k + 1) * 2 ^ e := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hch_le := bitDeletion_children_le_half hej (hceq ▸ hc)
        have hbad' : ¬ IsGoodOffsetPair r (r + (2 * k + 1) * 2 ^ e) := hceq ▸ hbad
        rcases bad_child_of_bad_unequal hr2 hbad' with hbadA | hbadB
        · have ha_le : countBit0 e r ≤ 2 ^ j := le_trans (Nat.le_add_right _ _) hch_le.1
          obtain ⟨m, hm1, hm2, hmf⟩ := ih _ _ hj1 hbadA ha_le hch_le.1
          have hreach : m ≤ countBit0Interval e r (5 * 2 ^ (j + 1) - 1) :=
            le_trans hm2 (countBit0Interval_ge_half hej)
          obtain ⟨n, hn_le, hfn⟩ := exists_eq_of_step_le_one (countBit0Interval e r)
            (countBit0Interval_zero e r) (countBit0Interval_succ_le e r) hreach
          have hn1 : 1 ≤ n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            subst hn0; rw [countBit0Interval_zero] at hfn; omega
          refine ⟨n, hn1, hn_le, ?_⟩
          rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, hfn]
          rintro ⟨hA, _⟩
          exact hmf hA
        · have hb_le : countBit1 e r ≤ 2 ^ j := le_trans (Nat.le_add_right _ _) hch_le.2
          obtain ⟨m, hm1, hm2, hmf⟩ := ih _ _ hj1 hbadB hb_le hch_le.2
          have hreach : m ≤ countBit1Interval e r (5 * 2 ^ (j + 1) - 1) :=
            le_trans hm2 (countBit1Interval_ge_half hej)
          obtain ⟨n, hn_le, hfn⟩ := exists_eq_of_step_le_one (countBit1Interval e r)
            (countBit1Interval_zero e r) (countBit1Interval_succ_le e r) hreach
          have hn1 : 1 ≤ n := by
            by_contra h0
            have hn0 : n = 0 := by omega
            subst hn0; rw [countBit1Interval_zero] at hfn; omega
          refine ⟨n, hn1, hn_le, ?_⟩
          rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, hfn]
          rintro ⟨_, hB⟩
          exact hmf hB

/-- Complete offset classification: `M_{r,c}(n)` has `GF(4)` spectrum for all `n ≥ 1` iff `IsGoodOffsetPair r c`. -/
theorem pascalWindow_classification_iff (r c : ℕ) :
    (∀ n : ℕ, 1 ≤ n → HasGF4Spectrum (pascalWindow r c n)) ↔ IsGoodOffsetPair r c := by
  constructor
  · intro hall
    by_contra hbad
    let j := max 1 (max r c)
    have hj : 1 ≤ j := le_max_left _ _
    have hr : r ≤ 2 ^ j := le_trans (le_trans (le_max_left r c) (le_max_right 1 _)) (Nat.lt_two_pow_self.le)
    have hc : c ≤ 2 ^ j := le_trans (le_trans (le_max_right r c) (le_max_right 1 _)) (Nat.lt_two_pow_self.le)
    obtain ⟨n, hn1, _, hnf⟩ := pascalWindow_worst_case_delay_upper j r c hj hbad hr hc
    exact hnf (hall n hn1)
  · intro hgood n _
    exact pascalWindow_good_hasGF4Spectrum hgood n

/-! ## Section 4: Sharpness of `5 * 2^j - 1` on `[0, 2^j]^2` (`j ≥ 1`) at `(2, 2^j)` and `(2^j, 2)` -/

lemma countBit0Interval_one_two (n : ℕ) :
    countBit0Interval 1 2 n = 2 * (n / 4) + (n % 4 - 2) := by
  unfold countBit0Interval countBit0
  have h2 : (2 / (2 * 2 ^ 1)) * 2 ^ 1 + min (2 % (2 * 2 ^ 1)) (2 ^ 1) = 2 := by decide
  rw [h2]
  have hdiv := Nat.div_add_mod n 4
  have hmod : n % 4 < 4 := Nat.mod_lt n (by omega)
  have h2n : 2 + n = 4 * (n / 4) + (2 + n % 4) := by omega
  by_cases hlt : n % 4 < 2
  · have hq : (2 + n) / 4 = n / 4 := by omega
    have hm : (2 + n) % 4 = 2 + n % 4 := by omega
    simp only [pow_one, show 2 * 2 = 4 by rfl, hq, hm]
    omega
  · have hq : (2 + n) / 4 = n / 4 + 1 := by omega
    have hm : (2 + n) % 4 = n % 4 - 2 := by omega
    simp only [pow_one, show 2 * 2 = 4 by rfl, hq, hm]
    omega

lemma pascalWindow_worst_case_delay_sharp_aux (j : ℕ) (hj : 1 ≤ j) :
    (∀ n : ℕ, 1 ≤ n → n < 5 * 2 ^ j - 1 → HasGF4Spectrum (pascalWindow 2 (2 ^ j) n)) ∧
      ¬ HasGF4Spectrum (pascalWindow 2 (2 ^ j) (5 * 2 ^ j - 1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      refine ⟨fun n _ hn => hasGF4Spectrum_2_2_of_lt_nine (by simpa using hn), ?_⟩
      simpa using not_hasGF4Spectrum_2_2_9
    · have hj1 : 1 ≤ j := by omega
      obtain ⟨ih_pass, ih_fail⟩ := ih hj1
      have h2j_even : 2 ∣ 2 ^ j := by
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact ⟨2 ^ j', by rw [pow_succ]; ring⟩
      rcases h2j_even with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by
        have : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
        omega
      have hceq : 2 ^ (j + 1) = 2 + (2 * (t - 1) + 1) * 2 ^ 1 := by
        rw [pow_succ, ht]; omega
      have hchild1 : 2 + (t - 1) * 2 ^ 1 = 2 ^ j := by
        rw [ht]; omega
      have hbd : ∀ n, HasGF4Spectrum (pascalWindow 2 (2 ^ (j + 1)) n) ↔
          HasGF4Spectrum (pascalWindow 2 (2 ^ j) (countBit0Interval 1 2 n)) := by
        intro n
        rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, countBit0_two, countBit1_two]
        simp only [Nat.one_ne_zero, ↓reduceIte, zero_add, hchild1]
        have h0 := pascalWindow_boundary_hasGF4Spectrum 0 ((t - 1 + 1) * 2)
          (countBit1Interval 1 2 n) (Or.inl (by omega))
        exact ⟨fun h => h.1, fun h => ⟨h, h0⟩⟩
      constructor
      · intro n _ hn
        rw [hbd]
        have hsz_lt : countBit0Interval 1 2 n < 5 * 2 ^ j - 1 := by
          rw [countBit0Interval_one_two]
          rw [pow_succ, ht] at hn
          rw [ht]
          omega
        by_cases h0 : countBit0Interval 1 2 n = 0
        · rw [h0]; exact pascalWindow_hasGF4Spectrum_zero 2 (2 ^ j)
        · exact ih_pass _ (by omega) hsz_lt
      · rw [hbd]
        have hsz_eq : countBit0Interval 1 2 (5 * 2 ^ (j + 1) - 1) = 5 * 2 ^ j - 1 := by
          rw [countBit0Interval_one_two, pow_succ, ht]
          omega
        rw [hsz_eq]
        exact ih_fail

/-- Sharpness of `5 * 2^j - 1` on `[0, 2^j]^2` (for integers `j ≥ 1`): `(2, 2^j)` and `(2^j, 2)` pass for all `1 ≤ n < 5 * 2^j - 1` and fail at `5 * 2^j - 1`. -/
theorem pascalWindow_worst_case_delay_sharp (j r c : ℕ) (hj : 1 ≤ j)
    (hrc : (r = 2 ∧ c = 2 ^ j) ∨ (r = 2 ^ j ∧ c = 2)) :
    (∀ n : ℕ, 1 ≤ n → n < 5 * 2 ^ j - 1 → HasGF4Spectrum (pascalWindow r c n)) ∧
      ¬ HasGF4Spectrum (pascalWindow r c (5 * 2 ^ j - 1)) := by
  rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pascalWindow_worst_case_delay_sharp_aux j hj
  · obtain ⟨hpass, hfail⟩ := pascalWindow_worst_case_delay_sharp_aux j hj
    refine ⟨fun n hn1 hn2 => (hasGF4Spectrum_comm (2 ^ j) 2 n).mpr (hpass n hn1 hn2), ?_⟩
    intro h
    exact hfail ((hasGF4Spectrum_comm (2 ^ j) 2 _).mp h)

end PascalMod2Windows
