/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Core Definitions (`PascalMod2Windows.Defs`)

Generated and checked by AI systems.

Defines `pascalWindow`, `HasGF4Spectrum`, and `IsGoodOffsetPair` verbatim matching `Challenge.lean`.
-/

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

end PascalMod2Windows
