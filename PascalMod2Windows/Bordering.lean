/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PascalMod2Windows.BitDeletion
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Doubling, Odd-Diagonal Similarity, Bordering, and Boundary Theorems (`PascalMod2Windows.Bordering`)

Generated and checked by AI systems.

Proves:
1. Even-diagonal doubling equivalence `HasGF4Spectrum (pascalWindow (2*s) (2*s) (2*m)) ↔ HasGF4Spectrum (pascalWindow s s m)`
   via `GF(4) = AdjoinRoot (X^2 + X + 1)`.
2. Odd-diagonal similarity `(pascalWindow (2*s+1) (2*s+1) (2*m)).charpoly = (pascalWindow s (s+1) m).charpoly ^ 2`.
3. Bordering identity `(pascalWindow 0 0 (n+1)).charpoly = (X+1) * p + p'` and involution parity
   giving `HasGF4Spectrum (pascalWindow 1 1 n) ↔ HasGF4Spectrum (pascalWindow 0 0 (n+1))`.
4. Independent pure-kernel proof of the unshifted `(0, 0)` splitting consequence of Bacher–Chapman (2004, Thm 1.4): `pascalWindow_zero_zero_hasGF4Spectrum`.
5. Full boundary theorem `pascalWindow_boundary_hasGF4Spectrum` (`r ≤ 1 ∨ c ≤ 1`).
6. Zero-edge invertibility and nilpotence `pascalWindow_zero_edge_det_and_nilpotent` (`r = 0 ∨ c = 0`).
-/

@[expose] public section

namespace PascalMod2Windows

open Polynomial Matrix

/-! ## Section 1: Block Determinant over `ZMod 2[X]` and `GF(4)` Doubling -/

lemma matrix_mul_scalar {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (c : R) :
    A * Matrix.scalar (Fin m) c = Matrix.scalar (Fin m) c * A := by
  ext i j
  rw [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact mul_comm _ _

lemma matrix_det_scalar {R : Type*} [CommRing R] {m : ℕ} (c : R) :
    (Matrix.scalar (Fin m) c).det = c ^ m := by
  rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For commuting lower blocks `C * D = D * C` over `(ZMod 2)[X]` with `D.det ≠ 0`,
`det [[A, B], [C, D]] = det (A * D + B * C)`. -/
lemma det_fromBlocks_commute_zmod2 {m : ℕ}
    (A B C D : Matrix (Fin m) (Fin m) (ZMod 2)[X])
    (hCD : C * D = D * C) (hD : D.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = (A * D + B * C).det := by
  have hmul : Matrix.fromBlocks A B C D * Matrix.fromBlocks D 0 C 1 =
      Matrix.fromBlocks (A * D + B * C) B 0 D := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_add, Matrix.mul_one]
    congr 1
    rw [hCD, zmod2_poly_matrix_add_self]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hdet
  exact mul_right_cancel₀ hD hdet

/-- The Kronecker doubling `fromBlocks M M M 0` has charpoly `det (X^2 I + X M + M^2)`. -/
lemma charpoly_fromBlocks_double {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (Matrix.fromBlocks M M M 0).charpoly =
      (Matrix.scalar (Fin m) (X ^ 2 : (ZMod 2)[X]) +
        Matrix.scalar (Fin m) (X : (ZMod 2)[X]) * M.map C +
        M.map C * M.map C).det := by
  unfold Matrix.charpoly
  rw [Matrix.charmatrix_fromBlocks]
  simp only [zmod2_poly_matrix_neg_eq, Matrix.charmatrix_zero]
  have hA : M.charmatrix = Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + M.map C :=
    zmod2_charmatrix_eq M
  rw [hA]
  have hCD : M.map C * Matrix.scalar (Fin m) (X : (ZMod 2)[X]) =
      Matrix.scalar (Fin m) (X : (ZMod 2)[X]) * M.map C :=
    matrix_mul_scalar (M.map C) X
  have hD : (Matrix.scalar (Fin m) (X : (ZMod 2)[X])).det ≠ 0 := by
    rw [matrix_det_scalar]
    exact pow_ne_zero m Polynomial.X_ne_zero
  rw [det_fromBlocks_commute_zmod2 _ _ _ _ hCD hD]
  congr 1
  rw [add_mul, ← map_mul, ← sq, matrix_mul_scalar]

/-- The quadratic factor `X^2 + X + 1` over `ZMod 2`. -/
noncomputable abbrev quadPoly : (ZMod 2)[X] := X ^ 2 + X + 1

/-- Explicit `GF(4)` constructed as `AdjoinRoot (X^2 + X + 1)` over `ZMod 2`. -/
abbrev GF4 : Type := AdjoinRoot quadPoly

instance : Fact (Irreducible quadPoly) := ⟨zmod2_quad_irreducible⟩

noncomputable instance : Field GF4 := AdjoinRoot.instField

/-- The primitive cube root of unity `ω` in `GF(4)`. -/
noncomputable def omega4 : GF4 := AdjoinRoot.root quadPoly

lemma gf4_add_self (x : GF4) : x + x = 0 := by
  have h2 : (2 : GF4) = 0 := by
    calc (2 : GF4) = AdjoinRoot.of quadPoly 2 := (map_ofNat (AdjoinRoot.of quadPoly) 2).symm
      _ = AdjoinRoot.of quadPoly 0 := congrArg (AdjoinRoot.of quadPoly) (by decide : (2 : ZMod 2) = 0)
      _ = 0 := map_zero _
  calc x + x = (2 : GF4) * x := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma gf4_neg_eq (x : GF4) : -x = x := by
  calc -x = -x + 0 := (add_zero _).symm
    _ = -x + (x + x) := by rw [gf4_add_self]
    _ = (-x + x) + x := (add_assoc _ _ _).symm
    _ = x := by rw [neg_add_cancel, zero_add]

lemma omega4_sq_add_omega4_add_one : omega4 ^ 2 + omega4 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root quadPoly
  simpa [quadPoly, omega4] using h

lemma omega4_add_sq : omega4 + omega4 ^ 2 = 1 := by
  calc omega4 + omega4 ^ 2
      = (omega4 ^ 2 + omega4 + 1) + 1 := by
          rw [add_assoc, gf4_add_self, add_zero, add_comm]
    _ = 0 + 1 := by rw [omega4_sq_add_omega4_add_one]
    _ = 1 := zero_add 1

lemma omega4_sq_eq : omega4 ^ 2 = omega4 + 1 := by
  have h := omega4_add_sq
  have := congrArg (· + omega4) h
  have h1 : omega4 + omega4 ^ 2 + omega4 = (omega4 + omega4) + omega4 ^ 2 := by ring
  rw [h1, gf4_add_self, zero_add, add_comm] at this
  exact this

lemma omega4_cube : omega4 ^ 3 = 1 := by
  calc omega4 ^ 3 = omega4 * omega4 ^ 2 := by ring
    _ = omega4 * (omega4 + 1) := by rw [omega4_sq_eq]
    _ = omega4 ^ 2 + omega4 := by ring
    _ = 1 := by rw [add_comm]; exact omega4_add_sq

lemma gf4_poly_add_self (p : GF4[X]) : p + p = 0 := by
  ext n; simp [gf4_add_self]

lemma gf4_poly_neg_eq (p : GF4[X]) : -p = p := by
  ext n; simp [gf4_neg_eq]

lemma charpoly_fromBlocks_double_map_GF4 {m : ℕ} (M : Matrix (Fin m) (Fin m) (ZMod 2)) :
    (Matrix.fromBlocks M M M 0).charpoly.map (AdjoinRoot.of quadPoly) =
      (M.charpoly.map (AdjoinRoot.of quadPoly)).comp (C (omega4 ^ 2) * X) *
      (M.charpoly.map (AdjoinRoot.of quadPoly)).comp (C omega4 * X) := by
  let f : ZMod 2 →+* GF4 := AdjoinRoot.of quadPoly
  let φ : (ZMod 2)[X] →+* GF4[X] := Polynomial.mapRingHom f
  let Mf : Matrix (Fin m) (Fin m) GF4[X] := M.map (C.comp f)
  change φ (Matrix.fromBlocks M M M 0).charpoly = _
  rw [charpoly_fromBlocks_double, RingHom.map_det]
  have hmat : φ.mapMatrix
        (Matrix.scalar (Fin m) (X ^ 2 : (ZMod 2)[X]) +
          Matrix.scalar (Fin m) (X : (ZMod 2)[X]) * M.map C +
          M.map C * M.map C) =
      (Matrix.scalar (Fin m) (X : GF4[X]) + Matrix.scalar (Fin m) (C omega4) * Mf) *
      (Matrix.scalar (Fin m) (X : GF4[X]) + Matrix.scalar (Fin m) (C (omega4 ^ 2)) * Mf) := by
    have h1 : φ.mapMatrix (M.map C) = Mf := by
      ext i j; simp [φ, Mf, f]
    have h2 : φ.mapMatrix (Matrix.scalar (Fin m) (X : (ZMod 2)[X])) =
        Matrix.scalar (Fin m) (X : GF4[X]) := by
      ext i j; by_cases hij : i = j <;> simp [φ, hij]
    have h3 : φ.mapMatrix (Matrix.scalar (Fin m) (X ^ 2 : (ZMod 2)[X])) =
        Matrix.scalar (Fin m) (X ^ 2 : GF4[X]) := by
      ext i j; by_cases hij : i = j <;> simp [φ, hij]
    rw [map_add, map_add, map_mul, map_mul, h1, h2, h3]
    rw [add_mul, mul_add, mul_add]
    have hsc1 : Matrix.scalar (Fin m) (X : GF4[X]) * Matrix.scalar (Fin m) (X : GF4[X]) =
        Matrix.scalar (Fin m) (X ^ 2 : GF4[X]) := by
      rw [← map_mul, sq]
    have hsc2 : Matrix.scalar (Fin m) (X : GF4[X]) * (Matrix.scalar (Fin m) (C (omega4 ^ 2)) * Mf) +
        Matrix.scalar (Fin m) (C omega4) * Mf * Matrix.scalar (Fin m) (X : GF4[X]) =
        Matrix.scalar (Fin m) (X : GF4[X]) * Mf := by
      rw [mul_assoc (Matrix.scalar (Fin m) (C omega4)), matrix_mul_scalar Mf,
        ← mul_assoc (Matrix.scalar (Fin m) (C omega4)), ← mul_assoc (Matrix.scalar (Fin m) (X : GF4[X])),
        ← add_mul, ← map_mul, ← map_mul, ← map_add]
      congr 1; congr 1
      calc X * C (omega4 ^ 2) + C omega4 * X = C (omega4 + omega4 ^ 2) * X := by
            rw [map_add]; ring
        _ = X := by rw [omega4_add_sq, map_one, one_mul]
    have hsc3 : Matrix.scalar (Fin m) (C omega4) * Mf *
        (Matrix.scalar (Fin m) (C (omega4 ^ 2)) * Mf) = Mf * Mf := by
      rw [mul_assoc (Matrix.scalar (Fin m) (C omega4)), ← mul_assoc Mf,
        matrix_mul_scalar Mf (C (omega4 ^ 2)), mul_assoc,
        ← mul_assoc (Matrix.scalar (Fin m) (C omega4)), ← map_mul, ← map_mul]
      have hc : omega4 * omega4 ^ 2 = 1 := by
        simpa [pow_succ'] using omega4_cube
      rw [hc, map_one, map_one, one_mul]
    rw [hsc1, hsc3]
    calc Matrix.scalar (Fin m) (X ^ 2 : GF4[X]) + Matrix.scalar (Fin m) (X : GF4[X]) * Mf + Mf * Mf
        = Matrix.scalar (Fin m) (X ^ 2 : GF4[X]) +
          (Matrix.scalar (Fin m) (X : GF4[X]) * (Matrix.scalar (Fin m) (C (omega4 ^ 2)) * Mf) +
           Matrix.scalar (Fin m) (C omega4) * Mf * Matrix.scalar (Fin m) (X : GF4[X])) + Mf * Mf := by
          rw [hsc2]
      _ = _ := by abel
  rw [hmat, Matrix.det_mul]
  have hfactor : ∀ u v : GF4, u * v = 1 →
      (Matrix.scalar (Fin m) (X : GF4[X]) + Matrix.scalar (Fin m) (C u) * Mf).det =
        (C u) ^ m * (M.charpoly.map f).comp (C v * X) := by
    intro u v huv
    have hsplit : Matrix.scalar (Fin m) (X : GF4[X]) + Matrix.scalar (Fin m) (C u) * Mf =
        Matrix.scalar (Fin m) (C u) * (Matrix.scalar (Fin m) (C v * X) + Mf) := by
      rw [mul_add, ← map_mul]
      congr 1; congr 1
      calc X = C (1 : GF4) * X := by simp
        _ = C (u * v) * X := by rw [huv]
        _ = C u * (C v * X) := by rw [map_mul, mul_assoc]
    rw [hsplit, Matrix.det_mul, matrix_det_scalar]
    congr 1
    let ψ : (ZMod 2)[X] →+* GF4[X] := Polynomial.eval₂RingHom (C.comp f) (C v * X)
    have hψ_eval : ∀ p : (ZMod 2)[X], ψ p = (p.map f).comp (C v * X) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, Polynomial.add_comp, hp, hq]
      | monomial k a =>
        simp [ψ, Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.monomial_comp]
    rw [← hψ_eval M.charpoly, Matrix.charpoly, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, zmod2_charmatrix_eq]
    by_cases hij : i = j
    · subst hij
      simp [ψ, Mf, f]
    · simp [ψ, Mf, f, hij]
  have huv1 : omega4 * omega4 ^ 2 = 1 := by simpa [pow_succ'] using omega4_cube
  have huv2 : omega4 ^ 2 * omega4 = 1 := by rw [mul_comm]; exact huv1
  rw [hfactor omega4 (omega4 ^ 2) huv1, hfactor (omega4 ^ 2) omega4 huv2]
  have hunit : (C omega4 : GF4[X]) ^ m * (C (omega4 ^ 2) : GF4[X]) ^ m = 1 := by
    rw [← mul_pow, ← map_mul, huv1, map_one, one_pow]
  calc (C omega4) ^ m * (M.charpoly.map f).comp (C (omega4 ^ 2) * X) *
        ((C (omega4 ^ 2)) ^ m * (M.charpoly.map f).comp (C omega4 * X))
      = ((C omega4) ^ m * (C (omega4 ^ 2)) ^ m) *
        ((M.charpoly.map f).comp (C (omega4 ^ 2) * X) * (M.charpoly.map f).comp (C omega4 * X)) := by ring
    _ = _ := by rw [hunit, one_mul]

lemma isGF4Poly_fromBlocks_double_of {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (hM : IsGF4Poly M.charpoly) : IsGF4Poly (Matrix.fromBlocks M M M 0).charpoly := by
  rcases hM with ⟨a, b, d, hch⟩
  refine ⟨2 * a, 2 * d, b + d, ?_⟩
  let f : ZMod 2 →+* GF4 := AdjoinRoot.of quadPoly
  apply Polynomial.map_injective f f.injective
  rw [charpoly_fromBlocks_double_map_GF4, hch]
  have hX : ((X : GF4[X]).comp (C (omega4 ^ 2) * X)) * ((X : GF4[X]).comp (C omega4 * X)) = X ^ 2 := by
    simp only [Polynomial.X_comp]
    have hc : (C (omega4 ^ 2) : GF4[X]) * C omega4 = 1 := by
      rw [← map_mul, show omega4 ^ 2 * omega4 = omega4 ^ 3 by ring, omega4_cube, map_one]
    calc C (omega4 ^ 2) * X * (C omega4 * X) = (C (omega4 ^ 2) * C omega4) * X ^ 2 := by ring
      _ = X ^ 2 := by rw [hc, one_mul]
  have hX1 : (((X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) *
      ((X + 1 : GF4[X]).comp (C omega4 * X))) = X ^ 2 + X + 1 := by
    simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp]
    have hc1 : (C (omega4 ^ 2) : GF4[X]) * C omega4 = 1 := by
      rw [← map_mul, show omega4 ^ 2 * omega4 = omega4 ^ 3 by ring, omega4_cube, map_one]
    have hc2 : (C (omega4 ^ 2) : GF4[X]) + C omega4 = 1 := by
      rw [← map_add, add_comm, omega4_add_sq, map_one]
    calc (C (omega4 ^ 2) * X + 1) * (C omega4 * X + 1)
        = (C (omega4 ^ 2) * C omega4) * X ^ 2 + (C (omega4 ^ 2) + C omega4) * X + 1 := by ring
      _ = X ^ 2 + X + 1 := by rw [hc1, hc2, one_mul, one_mul]
  have hQ : (((X ^ 2 + X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) *
      ((X ^ 2 + X + 1 : GF4[X]).comp (C omega4 * X))) = (X + 1) ^ 2 * (X ^ 2 + X + 1) := by
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    have hc1 : omega4 ^ 3 = 1 := omega4_cube
    have h4 : omega4 ^ 4 = omega4 := by
      calc omega4 ^ 4 = omega4 ^ 3 * omega4 := by ring
        _ = omega4 := by rw [hc1, one_mul]
    have hpow2 : (C (omega4 ^ 2) * X) ^ 2 = C omega4 * X ^ 2 := by
      rw [mul_pow, ← map_pow, show (omega4 ^ 2) ^ 2 = omega4 ^ 4 by ring, h4]
    have hpow1 : (C omega4 * X) ^ 2 = C (omega4 ^ 2) * X ^ 2 := by
      rw [mul_pow, ← map_pow]
    rw [hpow2, hpow1]
    have hprod_eq : (C omega4 * X ^ 2 + C (omega4 ^ 2) * X + 1) *
        (C (omega4 ^ 2) * X ^ 2 + C omega4 * X + 1) =
        C (omega4 * omega4 ^ 2) * X ^ 4 +
        C (omega4 ^ 2 + omega4 ^ 4) * X ^ 3 +
        C (omega4 + omega4 ^ 2 + omega4 * omega4 ^ 2) * X ^ 2 +
        C (omega4 ^ 2 + omega4) * X + 1 := by
      simp only [map_add, map_mul, map_pow]
      ring
    rw [hprod_eq]
    have e1 : omega4 * omega4 ^ 2 = 1 := by simpa [pow_succ'] using hc1
    have e2 : omega4 ^ 2 + omega4 ^ 4 = 1 := by rw [h4, add_comm]; exact omega4_add_sq
    have e3 : omega4 + omega4 ^ 2 + omega4 * omega4 ^ 2 = 0 := by
      rw [omega4_add_sq, e1, gf4_add_self]
    have e4 : omega4 ^ 2 + omega4 = 1 := by rw [add_comm]; exact omega4_add_sq
    rw [e3, e1, e2, e4, map_one, map_zero, one_mul, zero_mul, add_zero, one_mul, one_mul]
    have hrhs : (X + 1 : GF4[X]) ^ 2 * (X ^ 2 + X + 1) =
        X ^ 4 + ((X ^ 3 + X ^ 3) + X ^ 3) + ((X ^ 2 + X ^ 2) + (X ^ 2 + X ^ 2)) + ((X + X) + X) + 1 := by
      ring
    rw [hrhs]
    simp only [gf4_poly_add_self, zero_add, add_zero]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp]
  calc ((X : GF4[X]).comp (C (omega4 ^ 2) * X)) ^ a *
        ((X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) ^ b *
        ((X ^ 2 + X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) ^ d *
        (((X : GF4[X]).comp (C omega4 * X)) ^ a *
         ((X + 1 : GF4[X]).comp (C omega4 * X)) ^ b *
         ((X ^ 2 + X + 1 : GF4[X]).comp (C omega4 * X)) ^ d)
      = (((X : GF4[X]).comp (C (omega4 ^ 2) * X)) * ((X : GF4[X]).comp (C omega4 * X))) ^ a *
        (((X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) * ((X + 1 : GF4[X]).comp (C omega4 * X))) ^ b *
        (((X ^ 2 + X + 1 : GF4[X]).comp (C (omega4 ^ 2) * X)) *
          ((X ^ 2 + X + 1 : GF4[X]).comp (C omega4 * X))) ^ d := by ring
    _ = (X ^ 2) ^ a * (X ^ 2 + X + 1) ^ b * ((X + 1) ^ 2 * (X ^ 2 + X + 1)) ^ d := by
        rw [hX, hX1, hQ]
    _ = X ^ (2 * a) * (X + 1) ^ (2 * d) * (X ^ 2 + X + 1) ^ (b + d) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

lemma isGF4Poly_of_fromBlocks_double_aux {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h2 : IsGF4Poly (Matrix.fromBlocks M M M 0).charpoly)
    (L : Type) [Field L] [Algebra (ZMod 2) L]
    (ζ : L) (hζ_eq : ζ ^ 2 + ζ + 1 = 0)
    (αL : L) (hαL_root : Polynomial.aeval αL M.charpoly = 0) :
    αL ^ 4 = αL := by
  have hchar2L : ∀ x : L, x + x = 0 := by
    intro x
    have h2L : (2 : L) = 0 := by
      calc (2 : L) = algebraMap (ZMod 2) L 2 := (map_ofNat (algebraMap (ZMod 2) L) 2).symm
        _ = algebraMap (ZMod 2) L 0 := congrArg (algebraMap (ZMod 2) L) (by decide : (2 : ZMod 2) = 0)
        _ = 0 := map_zero _
    calc x + x = (2 : L) * x := by ring
      _ = 0 := by rw [h2L, zero_mul]
  have hζ_sq : ζ ^ 2 = ζ + 1 := by
    have := congrArg (· + (ζ + 1)) hζ_eq
    have hr : ζ ^ 2 + ζ + 1 + (ζ + 1) = ζ ^ 2 + (ζ + ζ) + (1 + 1) := by ring
    rw [hr, hchar2L, hchar2L, add_zero, add_zero, zero_add] at this
    exact this
  have hζ_cube : ζ ^ 3 = 1 := by
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ = ζ * (ζ + 1) := by rw [hζ_sq]
      _ = ζ ^ 2 + ζ := by ring
      _ = (ζ + 1) + ζ := by rw [hζ_sq]
      _ = (ζ + ζ) + 1 := by ring
      _ = 1 := by rw [hchar2L, zero_add]
  have hζ_ne : ζ ≠ 0 := by
    intro h0; simp [h0] at hζ_eq
  let emb : GF4 →+* L := AdjoinRoot.lift (algebraMap (ZMod 2) L) ζ (by
    simpa [quadPoly] using hζ_eq)
  have hemb_comp : emb.comp (AdjoinRoot.of quadPoly) = algebraMap (ZMod 2) L := by
    ext x; simp [emb]
  have hemb_ω : emb omega4 = ζ := by
    simp [emb, omega4]
  have hroot2 : Polynomial.aeval (ζ * αL) (Matrix.fromBlocks M M M 0).charpoly = 0 := by
    have hmap := congrArg (Polynomial.eval₂ emb (ζ * αL)) (charpoly_fromBlocks_double_map_GF4 M)
    have hlhs : Polynomial.eval₂ emb (ζ * αL)
        ((Matrix.fromBlocks M M M 0).charpoly.map (AdjoinRoot.of quadPoly)) =
        Polynomial.aeval (ζ * αL) (Matrix.fromBlocks M M M 0).charpoly := by
      rw [Polynomial.eval₂_map, hemb_comp, Polynomial.aeval_def]
    rw [hlhs, Polynomial.eval₂_mul] at hmap
    rw [hmap]
    have hfirst : Polynomial.eval₂ emb (ζ * αL)
        ((M.charpoly.map (AdjoinRoot.of quadPoly)).comp (C (omega4 ^ 2) * X)) = 0 := by
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        map_pow, hemb_ω]
      have harg : ζ ^ 2 * (ζ * αL) = αL := by
        calc ζ ^ 2 * (ζ * αL) = ζ ^ 3 * αL := by ring
          _ = αL := by rw [hζ_cube, one_mul]
      rw [harg, Polynomial.eval₂_map, hemb_comp, ← Polynomial.aeval_def, hαL_root]
    rw [hfirst, zero_mul]
  have h4 := (isGF4Poly_iff_roots_in_GF4 (Matrix.charpoly_monic _)).mp h2 L (ζ * αL) hroot2
  have h4L : ζ * αL ^ 4 = ζ * αL := by
    calc ζ * αL ^ 4 = (ζ ^ 3 * ζ) * αL ^ 4 := by rw [hζ_cube, one_mul]
      _ = (ζ * αL) ^ 4 := by ring
      _ = ζ * αL := h4
  exact mul_left_cancel₀ hζ_ne h4L

lemma irreducible_quad_of_no_root {K : Type*} [Field K]
    (hno : ∀ ζ : K, ζ ^ 2 + ζ + 1 ≠ 0) :
    Irreducible (X ^ 2 + X + 1 : K[X]) := by
  have hdeg : (X ^ 2 + X + 1 : K[X]).natDegree = 2 := by
    have : (X ^ 2 + X + 1 : K[X]) = X ^ 2 + (X + 1) := by ring
    rw [this]; compute_degree!
  have hq0 : (X ^ 2 + X + 1 : K[X]) ≠ 0 := by intro h; simp [h] at hdeg
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hq0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => hq0 (by rw [hab, h, mul_zero])
    have hdsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      have hc0 : a.coeff 0 ≠ 0 := by
        intro h0; apply ha0
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
      rw [Polynomial.isUnit_iff]
      exact ⟨a.coeff 0, hc0.isUnit, (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
    · by_cases hb : b.natDegree = 0
      · right
        have hc0 : b.coeff 0 ≠ 0 := by
          intro h0; apply hb0
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
        rw [Polynomial.isUnit_iff]
        exact ⟨b.coeff 0, hc0.isUnit, (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        let r : K := -(a.coeff 0) / (a.coeff 1)
        have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
            have hgt : a.natDegree < k + 2 := by rw [ha1]; omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
            simp
        have har : a.eval r = 0 := by
          rw [ha_eq]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        have hqr : (X ^ 2 + X + 1 : K[X]).eval r = 0 := by
          rw [hab, Polynomial.eval_mul, har, zero_mul]
        have hqr' : r ^ 2 + r + 1 = 0 := by simpa using hqr
        exact hno r hqr'

lemma isGF4Poly_of_fromBlocks_double {m : ℕ} {M : Matrix (Fin m) (Fin m) (ZMod 2)}
    (h2 : IsGF4Poly (Matrix.fromBlocks M M M 0).charpoly) : IsGF4Poly M.charpoly := by
  rw [isGF4Poly_iff_roots_in_GF4 (Matrix.charpoly_monic M)]
  intro K _ _ α hα
  by_cases hroot : ∃ ζ : K, ζ ^ 2 + ζ + 1 = 0
  · obtain ⟨ζ, hζ⟩ := hroot
    exact isGF4Poly_of_fromBlocks_double_aux h2 K ζ hζ α hα
  · have hno : ∀ ζ : K, ζ ^ 2 + ζ + 1 ≠ 0 := fun ζ h => hroot ⟨ζ, h⟩
    let qK : K[X] := X ^ 2 + X + 1
    have : Fact (Irreducible qK) := ⟨irreducible_quad_of_no_root hno⟩
    let L := AdjoinRoot qK
    let : Field L := AdjoinRoot.instField
    let : Algebra (ZMod 2) L :=
      RingHom.toAlgebra ((AdjoinRoot.of qK).comp (algebraMap (ZMod 2) K))
    let ζ : L := AdjoinRoot.root qK
    have hζ_eq : ζ ^ 2 + ζ + 1 = 0 := by
      simpa [qK, ζ] using AdjoinRoot.eval₂_root qK
    let αL : L := AdjoinRoot.of qK α
    have hαL_root : Polynomial.aeval αL M.charpoly = 0 := by
      have h1 := congrArg (AdjoinRoot.of qK) hα
      simpa [αL, Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.algebraMap_toAlgebra] using h1
    have hαL4 : αL ^ 4 = αL :=
      isGF4Poly_of_fromBlocks_double_aux h2 L ζ hζ_eq αL hαL_root
    apply (AdjoinRoot.of qK).injective
    simpa [αL, map_pow] using hαL4

/-- Parity-split equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` (`inl i ↦ 2*i`, `inr i ↦ 2*i+1`). -/
def evenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := fun
    | Sum.inl i => ⟨2 * i.1, by omega⟩
    | Sum.inr i => ⟨2 * i.1 + 1, by omega⟩
  invFun := fun u =>
    if u.1 % 2 = 0 then Sum.inl ⟨u.1 / 2, by omega⟩ else Sum.inr ⟨u.1 / 2, by omega⟩
  left_inv := fun
    | Sum.inl i => by
      have h : (2 * i.1) % 2 = 0 := by omega
      simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega
    | Sum.inr i => by
      have h : ¬ ((2 * i.1 + 1) % 2 = 0) := by omega
      simp only [h, ↓reduceIte]
      congr 1; ext; dsimp; omega
  right_inv := fun u => by
    by_cases h : u.1 % 2 = 0
    · simp only [h, ↓reduceIte]; ext; dsimp; omega
    · simp only [h, ↓reduceIte]; ext; dsimp; omega

lemma and_two_mul (a b : ℕ) : (2 * a &&& 2 * b) = 0 ↔ (a &&& b) = 0 := by
  have h1 : 2 * a = insertBit 0 false a := by simp [insertBit]; omega
  have h2 : 2 * b = insertBit 0 false b := by simp [insertBit]; omega
  rw [h1, h2, insertBit_and_eq_zero_iff]; simp

lemma and_two_mul_succ_left (a b : ℕ) : (2 * a + 1 &&& 2 * b) = 0 ↔ (a &&& b) = 0 := by
  have h1 : 2 * a + 1 = insertBit 0 true a := by simp [insertBit]; omega
  have h2 : 2 * b = insertBit 0 false b := by simp [insertBit]; omega
  rw [h1, h2, insertBit_and_eq_zero_iff]; simp

lemma and_two_mul_succ_right (a b : ℕ) : (2 * a &&& 2 * b + 1) = 0 ↔ (a &&& b) = 0 := by
  rw [Nat.and_comm, and_two_mul_succ_left, Nat.and_comm]

lemma and_two_mul_succ_both_ne (a b : ℕ) : (2 * a + 1 &&& 2 * b + 1) ≠ 0 := by
  have h1 : 2 * a + 1 = insertBit 0 true a := by simp [insertBit]; omega
  have h2 : 2 * b + 1 = insertBit 0 true b := by simp [insertBit]; omega
  rw [h1, h2, ne_eq, insertBit_and_eq_zero_iff]; simp

lemma pascalWindow_even_diag_reindex (s m : ℕ) :
    Matrix.reindex (evenOddEquiv m).symm (evenOddEquiv m).symm (pascalWindow (2 * s) (2 * s) (2 * m)) =
      Matrix.fromBlocks (pascalWindow s s m) (pascalWindow s s m) (pascalWindow s s m) 0 := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 2 * s = 2 * (i.1 + s) := by omega
      have h2 : 2 * j.1 + 2 * s = 2 * (j.1 + s) := by omega
      rw [h1, h2]; simp only [and_two_mul]
    | inr j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 2 * s = 2 * (i.1 + s) := by omega
      have h2 : 2 * j.1 + 1 + 2 * s = 2 * (j.1 + s) + 1 := by omega
      rw [h1, h2]; simp only [and_two_mul_succ_right]
  | inr i =>
    cases y with
    | inl j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 1 + 2 * s = 2 * (i.1 + s) + 1 := by omega
      have h2 : 2 * j.1 + 2 * s = 2 * (j.1 + s) := by omega
      rw [h1, h2]; simp only [and_two_mul_succ_left]
    | inr j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 1 + 2 * s = 2 * (i.1 + s) + 1 := by omega
      have h2 : 2 * j.1 + 1 + 2 * s = 2 * (j.1 + s) + 1 := by omega
      rw [h1, h2]
      simp [and_two_mul_succ_both_ne]

/-- Even-diagonal doubling equivalence for `HasGF4Spectrum`. -/
theorem pascalWindow_even_diag_hasGF4Spectrum_iff (s m : ℕ) :
    HasGF4Spectrum (pascalWindow (2 * s) (2 * s) (2 * m)) ↔ HasGF4Spectrum (pascalWindow s s m) := by
  have hch : (pascalWindow (2 * s) (2 * s) (2 * m)).charpoly =
      (Matrix.fromBlocks (pascalWindow s s m) (pascalWindow s s m) (pascalWindow s s m) 0).charpoly := by
    rw [← Matrix.charpoly_reindex (evenOddEquiv m).symm, pascalWindow_even_diag_reindex]
  change IsGF4Poly _ ↔ IsGF4Poly _
  rw [hch]
  exact ⟨isGF4Poly_of_fromBlocks_double, isGF4Poly_fromBlocks_double_of⟩

/-! ## Section 2: Odd-Equal-Offset Similarity (`M(2s+1, 2s+1; 2m)`) -/

lemma pascalWindow_odd_diag_pascal_add (s m : ℕ) :
    pascalWindow (s + 1) (s + 1) m = pascalWindow s (s + 1) m + pascalWindow (s + 1) s m := by
  ext i j
  have hcast : ∀ a b : ℕ, (if (a &&& b) = 0 then (1 : ZMod 2) else 0) =
      ((Nat.choose (a + b) a : ℕ) : ZMod 2) := by
    intro a b
    have hiff := nat_and_eq_zero_iff_odd_choose a b
    rw [Nat.odd_iff] at hiff
    by_cases h : (a &&& b) = 0
    · simp only [h, ↓reduceIte]
      have hm : Nat.choose (a + b) a % 2 = 1 := hiff.mp h
      rw [← ZMod.natCast_mod, hm]; simp
    · simp only [h, ↓reduceIte]
      have hm : Nat.choose (a + b) a % 2 = 0 := by
        have hlt := Nat.mod_lt (Nat.choose (a + b) a) (by omega : 0 < 2)
        have hne : Nat.choose (a + b) a % 2 ≠ 1 := fun h1 => h (hiff.mpr h1)
        omega
      rw [← ZMod.natCast_mod, hm]; simp
  simp only [Matrix.add_apply, pascalWindow, Matrix.of_apply]
  rw [hcast, hcast, hcast]
  have h1 : i.1 + (s + 1) + (j.1 + (s + 1)) = (i.1 + j.1 + 2 * s + 1) + 1 := by omega
  have h2 : i.1 + s + (j.1 + (s + 1)) = i.1 + j.1 + 2 * s + 1 := by omega
  have h3 : i.1 + (s + 1) + (j.1 + s) = i.1 + j.1 + 2 * s + 1 := by omega
  have h4 : i.1 + (s + 1) = (i.1 + s) + 1 := by omega
  rw [h1, h2, h3, h4, Nat.choose_succ_succ, Nat.cast_add]

lemma pascalWindow_odd_diag_reindex (s m : ℕ) :
    Matrix.reindex (evenOddEquiv m).symm (evenOddEquiv m).symm
        (pascalWindow (2 * s + 1) (2 * s + 1) (2 * m)) =
      Matrix.fromBlocks 0 (pascalWindow s (s + 1) m) (pascalWindow (s + 1) s m)
        (pascalWindow s (s + 1) m + pascalWindow (s + 1) s m) := by
  rw [← pascalWindow_odd_diag_pascal_add]
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply,
        pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + (2 * s + 1) = 2 * (i.1 + s) + 1 := by omega
      have h2 : 2 * j.1 + (2 * s + 1) = 2 * (j.1 + s) + 1 := by omega
      rw [h1, h2]; simp [and_two_mul_succ_both_ne]
    | inr j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + (2 * s + 1) = 2 * (i.1 + s) + 1 := by omega
      have h2 : 2 * j.1 + 1 + (2 * s + 1) = 2 * (j.1 + (s + 1)) := by omega
      rw [h1, h2]; simp only [and_two_mul_succ_left]
  | inr i =>
    cases y with
    | inl j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 1 + (2 * s + 1) = 2 * (i.1 + (s + 1)) := by omega
      have h2 : 2 * j.1 + (2 * s + 1) = 2 * (j.1 + s) + 1 := by omega
      rw [h1, h2]; simp only [and_two_mul_succ_right]
    | inr j =>
      simp only [evenOddEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, pascalWindow, Matrix.of_apply]
      have h1 : 2 * i.1 + 1 + (2 * s + 1) = 2 * (i.1 + (s + 1)) := by omega
      have h2 : 2 * j.1 + 1 + (2 * s + 1) = 2 * (j.1 + (s + 1)) := by omega
      rw [h1, h2]; simp only [and_two_mul]

/-- Odd-equal-offset characteristic polynomial identity:
`charpoly M(2s+1, 2s+1; 2m) = charpoly M(s, s+1; m)^2`. -/
theorem pascalWindow_odd_diag_charpoly (s m : ℕ) :
    (pascalWindow (2 * s + 1) (2 * s + 1) (2 * m)).charpoly =
      (pascalWindow s (s + 1) m).charpoly ^ 2 := by
  let U := pascalWindow s (s + 1) m
  let V := pascalWindow (s + 1) s m
  rw [← Matrix.charpoly_reindex (evenOddEquiv m).symm, pascalWindow_odd_diag_reindex]
  let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) (ZMod 2)[X] := Matrix.fromBlocks 1 0 1 1
  have hSdet : S.det = 1 := by
    simp [S]
  have hSS : S * S = 1 := by
    simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add]
    have h2 : (1 : Matrix (Fin m) (Fin m) (ZMod 2)[X]) + 1 = 0 := zmod2_poly_matrix_add_self 1
    rw [h2, Matrix.fromBlocks_one]
  have hconj : S * (Matrix.fromBlocks 0 U V (U + V)).charmatrix * S =
      Matrix.fromBlocks U.charmatrix (U.map C) 0 V.charmatrix := by
    rw [Matrix.charmatrix_fromBlocks]
    simp only [zmod2_poly_matrix_neg_eq, Matrix.charmatrix_zero]
    have hUV : (U + V).charmatrix = Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + U.map C + V.map C := by
      rw [zmod2_charmatrix_eq, add_assoc]
      congr 1
      ext i j
      simp
    rw [hUV]
    simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero, zero_add]
    have hX : Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + Matrix.scalar (Fin m) (X : (ZMod 2)[X]) = 0 :=
      zmod2_poly_matrix_add_self _
    have hU : U.map C + U.map C = 0 := zmod2_poly_matrix_add_self _
    have hV : V.map C + V.map C = 0 := zmod2_poly_matrix_add_self _
    have h1 : U.map C + (Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + U.map C + V.map C) =
        Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + V.map C := by
      calc U.map C + (Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + U.map C + V.map C)
          = (U.map C + U.map C) + (Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + V.map C) := by abel
        _ = Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + V.map C := by rw [hU, zero_add]
    have h2 : Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + V.map C +
        (Matrix.scalar (Fin m) (X : (ZMod 2)[X]) + V.map C) = 0 := zmod2_poly_matrix_add_self _
    rw [h1, h2, zmod2_charmatrix_eq U, zmod2_charmatrix_eq V]
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, hSdet, one_mul, mul_one, Matrix.det_fromBlocks_zero₂₁] at hdet
  change (Matrix.fromBlocks 0 U V (U + V)).charmatrix.det = U.charpoly ^ 2
  rw [hdet]
  change U.charpoly * V.charpoly = U.charpoly ^ 2
  rw [show V.charpoly = U.charpoly from pascalWindow_charpoly_comm (s + 1) s m, sq]

/-! ## Section 3: Bordered Determinant, Jacobi Formula, and Involution Parity -/

/-- Sum of all entries of a symmetric matrix over `(ZMod 2)[X]` equals its trace. -/
lemma sum_symmetric_zmod2_poly {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)[X])
    (hsym : Aᵀ = A) :
    ∑ i : Fin n, ∑ j : Fin n, A i j = ∑ i : Fin n, A i i := by
  have hsym_apply : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun hsym i) j
  have hsplit : ∀ i : Fin n, ∑ j : Fin n, A i j =
      A i i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), A i j := by
    intro i
    have hpart : Finset.univ =
        ({i} : Finset (Fin n)) ∪
          (Finset.univ.filter (fun j : Fin n => i < j) ∪
           Finset.univ.filter (fun j : Fin n => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    conv_lhs => rw [hpart]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton, add_assoc]
    · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    · rw [Finset.disjoint_singleton_left]; simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hpair : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), A i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), A i j := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact hsym_apply j i
    · rfl
  rw [add_assoc, hpair, zmod2_poly_add_self, add_zero]

/-- In `ZMod 2[X]`, `Equiv.Perm.sign σ` acts as `1`. -/
lemma zmod2_poly_sign_smul {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (p : (ZMod 2)[X]) :
    Equiv.Perm.sign σ • p = p := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, zmod2_poly_neg_eq]

/-- Determinant over `(ZMod 2)[X]` has no signs. -/
lemma det_zmod2_poly_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)[X]) :
    M.det = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M (σ i) i := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => zmod2_poly_sign_smul σ _

lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] {R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → R[X]) :
    (∏ i ∈ s, f i).derivative = ∑ i ∈ s, (f i).derivative * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Jacobi's formula for `charmatrix H` over `(ZMod 2)[X]`: `trace (adjugate H.charmatrix) = H.charpoly'`. -/
lemma trace_adjugate_charmatrix_eq_derivative {n : ℕ} (H : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ∑ i : Fin n, Matrix.adjugate H.charmatrix i i = H.charpoly.derivative := by
  let A := H.charmatrix
  have hderiv_entry : ∀ i j : Fin n, (A i j).derivative = if i = j then 1 else 0 := by
    intro i j
    have hAij : A i j = (if i = j then (X : (ZMod 2)[X]) else 0) + C (H i j) := by
      have h1 := congrFun (congrFun (zmod2_charmatrix_eq H) i) j
      simpa [A, Matrix.scalar_apply, Matrix.diagonal_apply] using h1
    rw [hAij]
    by_cases hij : i = j <;> simp [hij]
  have hch_deriv : H.charpoly.derivative =
      ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
        (if σ i = i then (1 : (ZMod 2)[X]) else 0) * ∏ j ∈ Finset.univ.erase i, A (σ j) j := by
    change A.det.derivative = _
    rw [det_zmod2_poly_eq_sum, map_sum]
    have hdp : ∀ σ : Equiv.Perm (Fin n),
        (∏ i : Fin n, A (σ i) i).derivative =
          ∑ i : Fin n, (A (σ i) i).derivative * ∏ j ∈ Finset.univ.erase i, A (σ j) j := fun σ =>
      derivative_finset_prod Finset.univ (fun i => A (σ i) i)
    calc (∑ σ : Equiv.Perm (Fin n), (∏ i : Fin n, A (σ i) i).derivative)
        = ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
            (A (σ i) i).derivative * ∏ j ∈ Finset.univ.erase i, A (σ j) j :=
          Finset.sum_congr rfl fun σ _ => hdp σ
      _ = ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            (A (σ i) i).derivative * ∏ j ∈ Finset.univ.erase i, A (σ j) j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by
          rw [hderiv_entry]
  rw [hch_deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.adjugate_apply, det_zmod2_poly_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hfix : σ i = i
  · simp only [hfix, ↓reduceIte, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : A.updateRow i (Pi.single i 1) (σ i) i = 1 := by
      rw [hfix, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjne : σ j ≠ i := by
      intro heq
      have := σ.injective (heq.trans hfix.symm)
      exact (Finset.mem_erase.mp hj).1 this
    rw [Matrix.updateRow_ne hjne]
  · simp only [hfix, ↓reduceIte, zero_mul]
    have hzero : A.updateRow i (Pi.single i 1) (σ (σ.symm i)) (σ.symm i) = 0 := by
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm i ≠ i := by
        intro heq
        apply hfix
        calc σ i = σ (σ.symm i) := by rw [heq]
          _ = i := Equiv.apply_symm_apply σ i
      exact Pi.single_eq_of_ne hne 1
    exact Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) hzero

/-- Bordered determinant over `(ZMod 2)[X]` with `B.det ≠ 0`. -/
lemma det_bordered_zmod2_poly {n : ℕ}
    (a : (ZMod 2)[X]) (u v : Fin n → (ZMod 2)[X])
    (B : Matrix (Fin n) (Fin n) (ZMod 2)[X]) (hB : B.det ≠ 0) :
    (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => a)
        (Matrix.of fun (_ : Unit) j => u j)
        (Matrix.of fun i (_ : Unit) => v i) B).det =
      a * B.det + ∑ i : Fin n, ∑ j : Fin n, u i * Matrix.adjugate B i j * v j := by
  let M : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (ZMod 2)[X] :=
    Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => u j)
      (Matrix.of fun i _ => v i) B
  let R : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) (ZMod 2)[X] :=
    Matrix.fromBlocks (Matrix.of fun _ _ => B.det) 0
      (Matrix.of fun i _ => (Matrix.adjugate B *ᵥ v) i) 1
  have hmul : M * R = Matrix.fromBlocks
      (Matrix.of fun _ _ => a * B.det + ∑ i : Fin n, ∑ j : Fin n, u i * Matrix.adjugate B i j * v j)
      (Matrix.of fun _ j => u j) 0 B := by
    simp only [M, R, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · ext _ _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique,
        Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    · ext i _
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique,
        Matrix.zero_apply]
      have hBav : ∑ j : Fin n, B i j * (Matrix.adjugate B *ᵥ v) j = B.det * v i := by
        have h1 : (B * Matrix.adjugate B) *ᵥ v = (B.det • (1 : Matrix (Fin n) (Fin n) (ZMod 2)[X])) *ᵥ v := by
          rw [Matrix.mul_adjugate]
        rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
        have h2 := congrFun h1 i
        simpa [Matrix.mulVec, dotProduct] using h2
      rw [hBav, mul_comm (v i), zmod2_poly_add_self]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hdet
  rw [Matrix.det_unique (Matrix.of fun (_ _ : Unit) => B.det),
    Matrix.det_unique (Matrix.of fun (_ _ : Unit) => _)] at hdet
  simp only [Matrix.of_apply] at hdet
  exact mul_right_cancel₀ hB hdet

/-- Equivalence `Unit ⊕ Fin n ≃ Fin (n + 1)` (`inl () ↦ 0`, `inr i ↦ i.succ`). -/
def zeroSuccEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun := fun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun := fun u =>
    if h : u.1 = 0 then Sum.inl () else Sum.inr ⟨u.1 - 1, by omega⟩
  left_inv := fun
    | Sum.inl () => by simp
    | Sum.inr i => by simp
  right_inv := fun u => by
    by_cases h : u.1 = 0
    · simp only [h, ↓reduceDIte]; ext; exact h.symm
    · simp only [h, ↓reduceDIte]; ext; simp; omega

/-- Bordering identity: `charpoly M(0, 0; n + 1) = (X + 1) * charpoly M(1, 1; n) + (charpoly M(1, 1; n))'`. -/
theorem pascalWindow_zero_zero_succ_charpoly (n : ℕ) :
    (pascalWindow 0 0 (n + 1)).charpoly =
      (X + 1) * (pascalWindow 1 1 n).charpoly + (pascalWindow 1 1 n).charpoly.derivative := by
  let H := pascalWindow 1 1 n
  have hre : Matrix.reindex (zeroSuccEquiv n).symm (zeroSuccEquiv n).symm (pascalWindow 0 0 (n + 1)) =
      Matrix.fromBlocks (Matrix.of fun _ _ => (1 : ZMod 2))
        (Matrix.of fun _ _ => (1 : ZMod 2))
        (Matrix.of fun _ _ => (1 : ZMod 2)) H := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases x with
    | inl u =>
      cases y with
      | inl v => simp [zeroSuccEquiv, pascalWindow]
      | inr j => simp [zeroSuccEquiv, pascalWindow]
    | inr i =>
      cases y with
      | inl v => simp [zeroSuccEquiv, pascalWindow]
      | inr j =>
        simp only [zeroSuccEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, H, pascalWindow,
          Matrix.of_apply, Fin.val_succ, add_zero]
  rw [← Matrix.charpoly_reindex (zeroSuccEquiv n).symm, hre]
  unfold Matrix.charpoly
  rw [Matrix.charmatrix_fromBlocks]
  simp only [zmod2_poly_matrix_neg_eq]
  have h11 : (Matrix.of fun (_ _ : Unit) => (1 : ZMod 2)).charmatrix =
      Matrix.of fun (_ _ : Unit) => (X + 1 : (ZMod 2)[X]) := by
    ext _ _; rw [zmod2_charmatrix_eq]; simp
  have h12 : (Matrix.of fun (_ : Unit) (_ : Fin n) => (1 : ZMod 2)).map C =
      Matrix.of fun (_ : Unit) (_ : Fin n) => (1 : (ZMod 2)[X]) := by
    ext _ _; simp
  have h21 : (Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : ZMod 2)).map C =
      Matrix.of fun (_ : Fin n) (_ : Unit) => (1 : (ZMod 2)[X]) := by
    ext _ _; simp
  rw [h11, h12, h21]
  have hHdet : H.charmatrix.det ≠ 0 := H.charpoly_monic.ne_zero
  rw [det_bordered_zmod2_poly (X + 1) (fun _ => 1) (fun _ => 1) H.charmatrix hHdet]
  simp only [one_mul, mul_one]
  have hsym : (Matrix.adjugate H.charmatrix)ᵀ = Matrix.adjugate H.charmatrix := by
    rw [Matrix.adjugate_transpose, ← Matrix.charmatrix_transpose, pascalWindow_transpose]
  rw [sum_symmetric_zmod2_poly _ hsym, trace_adjugate_charmatrix_eq_derivative]
  rfl

/-- Involution parity: `charpoly M(1, 1; n)` is supported only on degrees `≡ n (mod 2)`. -/
lemma charpoly_one_one_coeff_parity (n k : ℕ) (hpar : k % 2 ≠ n % 2) :
    (pascalWindow 1 1 n).charpoly.coeff k = 0 := by
  let H := pascalWindow 1 1 n
  let A := H.charmatrix
  have hHsym : ∀ i j : Fin n, H j i = H i j := fun i j =>
    congrFun (congrFun (pascalWindow_transpose 1 1 n) i) j
  have hHdiag : ∀ i : Fin n, H i i = 0 := by
    intro i
    simp only [H, pascalWindow, Matrix.of_apply, Nat.and_self]
    simp
  have hAsym : ∀ i j : Fin n, A j i = A i j := by
    intro i j
    rw [show A = Matrix.scalar (Fin n) (X : (ZMod 2)[X]) + H.map C from zmod2_charmatrix_eq H]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, hHsym]
  have hAdiag : ∀ i : Fin n, A i i = X := by
    intro i
    rw [show A = Matrix.scalar (Fin n) (X : (ZMod 2)[X]) + H.map C from zmod2_charmatrix_eq H]
    simp [hHdiag]
  let term : Equiv.Perm (Fin n) → (ZMod 2)[X] := fun σ => ∏ i : Fin n, A (σ i) i
  have hterm_inv : ∀ σ : Equiv.Perm (Fin n), term σ⁻¹ = term σ := by
    intro σ
    dsimp only [term]
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun i _ => ?_
    change A (σ.symm (σ i)) (σ i) = A (σ i) i
    rw [Equiv.symm_apply_apply, hAsym]
  have hdet : H.charpoly = ∑ σ : Equiv.Perm (Fin n), term σ := det_zmod2_poly_eq_sum A
  rw [hdet, Polynomial.finsetSum_coeff]
  have hsum_invol : (∑ σ : Equiv.Perm (Fin n), (term σ).coeff k) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ = σ), (term σ).coeff k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm (Fin n) => σ⁻¹ = σ)]
    have hcancel : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ≠ σ),
        (term σ).coeff k) = 0 := by
      let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ⁻¹ ≠ σ)
      have hinv_mem : ∀ σ ∈ S, σ⁻¹ ∈ S := by
        intro σ hσ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inv_inv] at hσ ⊢
        exact Ne.symm hσ
      -- Use a linear order on `Perm (Fin n)` via `Equiv.Perm` embedding into `Fin n → Fin n`?
      -- Even simpler: over `ZMod 2`, `∑ σ ∈ S, f σ = 0` whenever there is a fixed-point-free involution `inv` with `f (inv σ) = f σ`!
      -- Proof via `Finset.strongInduction` on `S`!
      have hgen : ∀ (T : Finset (Equiv.Perm (Fin n))),
          (∀ σ ∈ T, σ⁻¹ ∈ T) → (∀ σ ∈ T, σ⁻¹ ≠ σ) →
          (∑ σ ∈ T, (term σ).coeff k) = 0 := by
        intro T
        induction T using Finset.strongInduction with
        | H T ih =>
          intro hcl hfp
          by_cases hemp : T = ∅
          · simp [hemp]
          · obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hσi : σ⁻¹ ∈ T := hcl σ hσ
            have hne : σ⁻¹ ≠ σ := hfp σ hσ
            let T' := (T.erase σ).erase σ⁻¹
            have hsub : T' ⊂ T := by
              refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
              · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
              · intro heq
                have : σ ∈ T' := heq.symm ▸ hσ
                exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
            have hcl' : ∀ τ ∈ T', τ⁻¹ ∈ T' := by
              intro τ hτ
              rcases Finset.mem_erase.mp hτ with ⟨h1, h2⟩
              rcases Finset.mem_erase.mp h2 with ⟨h3, h4⟩
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl τ h4⟩⟩
              · intro heq; exact h3 (by simpa using congrArg Inv.inv heq)
              · intro heq; exact h1 (by simpa using congrArg Inv.inv heq)
            have hfp' : ∀ τ ∈ T', τ⁻¹ ≠ τ := fun τ hτ =>
              hfp τ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hτ)
            have hT_eq : T = insert σ (insert σ⁻¹ T') := by
              ext τ
              simp only [T', Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : τ = σ <;> by_cases h2 : τ = σ⁻¹ <;> simp_all
            have hmem1 : σ ∉ insert σ⁻¹ T' := by
              simp [T', Ne.symm hne]
            have hmem2 : σ⁻¹ ∉ T' := by simp [T']
            rw [hT_eq, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih T' hsub hcl' hfp',
              add_zero, hterm_inv, zmod2_add_self]
      exact hgen S hinv_mem (fun σ hσ => (Finset.mem_filter.mp hσ).2)
    rw [hcancel, add_zero]
  rw [hsum_invol]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hinvol : σ⁻¹ = σ := (Finset.mem_filter.mp hσ).2
  let F := Finset.univ.filter (fun i : Fin n => σ i = i)
  let G := Finset.univ.filter (fun i : Fin n => σ i ≠ i)
  have hpart : Finset.univ = F ∪ G := by
    ext i; simp only [F, G, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em (σ i = i)
  have hdisj : Disjoint F G := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; exact h2 h1
  have hG_even : Even G.card := by
    have hgen : ∀ (T : Finset (Fin n)), (∀ i ∈ T, σ i ∈ T) → (∀ i ∈ T, σ i ≠ i) → Even T.card := by
      intro T
      induction T using Finset.strongInduction with
      | H T ih =>
        intro hcl hfp
        by_cases hemp : T = ∅
        · simp [hemp]
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hsi : σ i ∈ T := hcl i hi
          have hne : σ i ≠ i := hfp i hi
          have hss : σ (σ i) = i := by
            have := congrArg (fun τ : Equiv.Perm (Fin n) => τ (σ i)) hinvol
            simpa using this.symm
          let T' := (T.erase i).erase (σ i)
          have hsub : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr
            ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
             fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp (heq.symm ▸ hi)).2).1 rfl⟩
          have hcl' : ∀ j ∈ T', σ j ∈ T' := by
            intro j hj
            rcases Finset.mem_erase.mp hj with ⟨h1, h2⟩
            rcases Finset.mem_erase.mp h2 with ⟨h3, h4⟩
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl j h4⟩⟩
            · intro heq; exact h3 (σ.injective heq)
            · intro heq
              have hssj : σ (σ j) = j := by
                have := congrArg (fun τ : Equiv.Perm (Fin n) => τ (σ j)) hinvol
                simpa using this.symm
              exact h1 (by rw [← heq, hssj])
          have hfp' : ∀ j ∈ T', σ j ≠ j := fun j hj =>
            hfp j ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _) hj)
          have hT_eq : T = insert i (insert (σ i) T') := by
            ext j; simp only [T', Finset.mem_insert, Finset.mem_erase]
            by_cases h1 : j = i <;> by_cases h2 : j = σ i <;> simp_all
          have hm1 : i ∉ insert (σ i) T' := by simp [T', Ne.symm hne]
          have hm2 : σ i ∉ T' := by simp [T']
          rw [hT_eq, Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2]
          rcases ih T' hsub hcl' hfp' with ⟨m, hm⟩
          exact ⟨m + 1, by omega⟩
    refine hgen G ?_ (fun i hi => (Finset.mem_filter.mp hi).2)
    intro i hi
    have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    have hss : σ (σ i) = i := by
      have := congrArg (fun τ : Equiv.Perm (Fin n) => τ (σ i)) hinvol
      simpa using this.symm
    exact hne (hss.symm.trans heq).symm
  have hF_par : F.card % 2 = n % 2 := by
    have hcard : F.card + G.card = n := by
      have := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj] at this
      exact this.symm
    rcases hG_even with ⟨m, hm⟩
    omega
  have hterm_eq : term σ = C (∏ i ∈ G, H (σ i) i) * X ^ F.card := by
    dsimp only [term]
    rw [hpart, Finset.prod_union hdisj, mul_comm]
    congr 1
    · rw [map_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
      rw [show A = Matrix.scalar (Fin n) (X : (ZMod 2)[X]) + H.map C from zmod2_charmatrix_eq H]
      simp [hne]
    · calc (∏ i ∈ F, A (σ i) i) = ∏ i ∈ F, (X : (ZMod 2)[X]) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hf : σ i = i := (Finset.mem_filter.mp hi).2
            rw [hf, hAdiag]
        _ = X ^ F.card := Finset.prod_const X
  rw [hterm_eq, Polynomial.coeff_C_mul_X_pow]
  have hkne : k ≠ F.card := by omega
  simp [hkne]

/-- For `n` even, `(pascalWindow 1 1 n).charpoly.derivative = 0`. -/
lemma charpoly_one_one_derivative_even {n : ℕ} (hn : Even n) :
    (pascalWindow 1 1 n).charpoly.derivative = 0 := by
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_zero]
  by_cases hk : Even k
  · have hodd : (k + 1) % 2 ≠ n % 2 := by
      rcases hk with ⟨a, rfl⟩; rcases hn with ⟨b, rfl⟩; omega
    rw [charpoly_one_one_coeff_parity n (k + 1) hodd, zero_mul]
  · have hcast : ((k + 1 : ℕ) : ZMod 2) = 0 := by
      have hm : (k + 1) % 2 = 0 := by
        rw [Nat.even_iff] at hk; omega
      rw [← ZMod.natCast_mod, hm]; simp
    rw [← Nat.cast_succ, hcast, mul_zero]

/-- For `n` odd, `X * (pascalWindow 1 1 n).charpoly.derivative = (pascalWindow 1 1 n).charpoly`. -/
lemma X_mul_charpoly_one_one_derivative_odd {n : ℕ} (hn : Odd n) :
    X * (pascalWindow 1 1 n).charpoly.derivative = (pascalWindow 1 1 n).charpoly := by
  ext k
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    have hpar : 0 % 2 ≠ n % 2 := by rcases hn with ⟨b, rfl⟩; omega
    exact (charpoly_one_one_coeff_parity n 0 hpar).symm
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    by_cases hk : Even k
    · have hcast : ((k + 1 : ℕ) : ZMod 2) = 1 := by
        rcases hk with ⟨a, rfl⟩
        have hm : (a + a + 1) % 2 = 1 := by omega
        rw [← ZMod.natCast_mod, hm]; simp
      rw [← Nat.cast_succ, hcast, mul_one]
    · have hcast : ((k + 1 : ℕ) : ZMod 2) = 0 := by
        rw [Nat.even_iff] at hk
        have hm : (k + 1) % 2 = 0 := by omega
        rw [← ZMod.natCast_mod, hm]; simp
      have hpar : (k + 1) % 2 ≠ n % 2 := by
        rw [Nat.even_iff] at hk; rcases hn with ⟨b, rfl⟩; omega
      rw [← Nat.cast_succ, hcast, mul_zero, charpoly_one_one_coeff_parity n (k + 1) hpar]

/-- For even `n`, `charpoly M(0, 0; n + 1) = (X + 1) * charpoly M(1, 1; n)`. -/
theorem pascalWindow_zero_zero_succ_charpoly_even {n : ℕ} (hn : Even n) :
    (pascalWindow 0 0 (n + 1)).charpoly = (X + 1) * (pascalWindow 1 1 n).charpoly := by
  rw [pascalWindow_zero_zero_succ_charpoly, charpoly_one_one_derivative_even hn, add_zero]

/-- For odd `n`, `X * charpoly M(0, 0; n + 1) = (X^2 + X + 1) * charpoly M(1, 1; n)`. -/
theorem X_mul_pascalWindow_zero_zero_succ_charpoly_odd {n : ℕ} (hn : Odd n) :
    X * (pascalWindow 0 0 (n + 1)).charpoly = (X ^ 2 + X + 1) * (pascalWindow 1 1 n).charpoly := by
  rw [pascalWindow_zero_zero_succ_charpoly, mul_add, ← mul_assoc,
    X_mul_charpoly_one_one_derivative_odd hn]
  ring

/-- Full `(1, 1)` vs `(0, 0)` equivalence for all `n`. -/
theorem pascalWindow_one_one_hasGF4Spectrum_iff (n : ℕ) :
    HasGF4Spectrum (pascalWindow 1 1 n) ↔ HasGF4Spectrum (pascalWindow 0 0 (n + 1)) := by
  have hm1 : (X + 1 : (ZMod 2)[X]).Monic := by
    simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
  rcases Nat.even_or_odd n with hn | hn
  · change IsGF4Poly _ ↔ IsGF4Poly _
    rw [pascalWindow_zero_zero_succ_charpoly_even hn,
      isGF4Poly_mul_iff hm1 (Matrix.charpoly_monic _)]
    simp [isGF4Poly_X_add_one]
  · change IsGF4Poly _ ↔ IsGF4Poly _
    have h1 : IsGF4Poly (X * (pascalWindow 0 0 (n + 1)).charpoly) ↔
        IsGF4Poly (pascalWindow 0 0 (n + 1)).charpoly := by
      rw [isGF4Poly_mul_iff monic_X (Matrix.charpoly_monic _)]
      simp [isGF4Poly_X]
    have h2 : IsGF4Poly ((X ^ 2 + X + 1) * (pascalWindow 1 1 n).charpoly) ↔
        IsGF4Poly (pascalWindow 1 1 n).charpoly := by
      rw [isGF4Poly_mul_iff (isGF4Poly_monic isGF4Poly_quad) (Matrix.charpoly_monic _)]
      simp [isGF4Poly_quad]
    rw [← h1, ← h2, X_mul_pascalWindow_zero_zero_succ_charpoly_odd hn]

/-! ## Section 4: Unshifted `(0, 0)` Splitting Consequence of Bacher–Chapman (2004, Thm 1.4) and Boundary Theorem -/

lemma pascalWindow_charpoly_zero (r c : ℕ) : (pascalWindow r c 0).charpoly = 1 :=
  Matrix.charpoly_isEmpty

lemma pascalWindow_hasGF4Spectrum_zero (r c : ℕ) : HasGF4Spectrum (pascalWindow r c 0) := by
  change IsGF4Poly _
  rw [pascalWindow_charpoly_zero]
  exact isGF4Poly_one

lemma pascalWindow_zero_one_one_charpoly : (pascalWindow 0 1 1).charpoly = X + 1 := by
  unfold Matrix.charpoly
  rw [Matrix.det_unique, zmod2_charmatrix_eq]
  simp [pascalWindow]

lemma pascalWindow_zero_zero_one_charpoly : (pascalWindow 0 0 1).charpoly = X + 1 := by
  unfold Matrix.charpoly
  rw [Matrix.det_unique, zmod2_charmatrix_eq]
  simp [pascalWindow]

lemma countBit0_one (e : ℕ) : countBit0 e 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, countBit0_succ, countBit0_zero]
  simp

lemma countBit1_one (e : ℕ) : countBit1 e 1 = 0 := by
  have := countBit0_add_countBit1 e 1
  rw [countBit0_one] at this; omega

lemma countBit1Interval_zero_lt (e n : ℕ) (hn : 0 < n) : countBit1Interval e 0 n < n := by
  have hge : 1 ≤ countBit0 e n := by
    rw [← countBit0_one e]
    exact countBit0_mono e hn
  have hsum := countBit0_add_countBit1 e n
  unfold countBit1Interval
  rw [zero_add, countBit1_zero, Nat.sub_zero]
  omega

/-- Mutual strong induction proving both the unshifted `(0, 0)` splitting consequence of Bacher–Chapman (2004, Thm 1.4) and `(0, 1)` for all `n`. -/
lemma pascalWindow_zero_zero_and_zero_one_hasGF4Spectrum (n : ℕ) :
    HasGF4Spectrum (pascalWindow 0 0 n) ∧ HasGF4Spectrum (pascalWindow 0 1 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨pascalWindow_hasGF4Spectrum_zero 0 0, pascalWindow_hasGF4Spectrum_zero 0 1⟩
    | 1 =>
      exact ⟨⟨0, 1, 0, by simp [pascalWindow_zero_zero_one_charpoly]⟩,
             ⟨0, 1, 0, by simp [pascalWindow_zero_one_one_charpoly]⟩⟩
    | n + 2 =>
      have h00 : HasGF4Spectrum (pascalWindow 0 0 (n + 2)) := by
        rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_eq : n + 2 = 2 * m := by omega
          rw [hm_eq]
          exact (pascalWindow_even_diag_hasGF4Spectrum_iff 0 m).mpr (ih m (by omega)).1
        · have hm_eq : n + 2 = 2 * m + 1 := by omega
          rw [hm_eq, ← pascalWindow_one_one_hasGF4Spectrum_iff (2 * m)]
          change IsGF4Poly _
          rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, pascalWindow_odd_diag_charpoly 0 m]
          exact isGF4Poly_pow (ih m (by omega)).2 2
      have h01 : HasGF4Spectrum (pascalWindow 0 1 (n + 2)) := by
        have hbd := pascalWindow_hasGF4Spectrum_bitDeletion 0 0 0 (n + 2)
        simp only [zero_add, mul_zero, pow_zero, mul_one, countBit0_zero, countBit1_zero] at hbd
        rw [hbd]
        have hltA : countBit0Interval 0 0 (n + 2) < n + 2 := by
          unfold countBit0Interval countBit0; simp; omega
        have hltB : countBit1Interval 0 0 (n + 2) < n + 2 :=
          countBit1Interval_zero_lt 0 (n + 2) (by omega)
        exact ⟨(ih _ hltA).1, (ih _ hltB).2⟩
      exact ⟨h00, h01⟩

/-- Unshifted corner `(0, 0)` (unshifted splitting consequence of Bacher–Chapman 2004, Thm 1.4): every `M_{0,0}(n)` has spectrum in `GF(4)`. -/
theorem pascalWindow_zero_zero_hasGF4Spectrum (n : ℕ) :
    HasGF4Spectrum (pascalWindow 0 0 n) :=
  (pascalWindow_zero_zero_and_zero_one_hasGF4Spectrum n).1

/-- Row `r = 0`: every `M_{0,c}(n)` has spectrum in `GF(4)`. -/
lemma pascalWindow_zero_left_hasGF4Spectrum (c n : ℕ) :
    HasGF4Spectrum (pascalWindow 0 c n) := by
  induction c using Nat.strong_induction_on generalizing n with
  | h c ihc =>
    by_cases hc0 : c = 0
    · subst hc0; exact pascalWindow_zero_zero_hasGF4Spectrum n
    · obtain ⟨e, k, hck⟩ := exists_odd_mul_two_pow (Nat.pos_of_ne_zero hc0)
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        by_cases hn0 : n = 0
        · subst hn0; exact pascalWindow_hasGF4Spectrum_zero 0 c
        · have hbd := pascalWindow_hasGF4Spectrum_bitDeletion e 0 k n
          simp only [zero_add, countBit0_zero, countBit1_zero] at hbd
          rw [hck, hbd]
          have h1 : k * 2 ^ e < c := by
            have := Nat.two_pow_pos e; rw [hck]; nlinarith
          refine ⟨ihc (k * 2 ^ e) h1 _, ?_⟩
          by_cases hk0 : k = 0
          · subst hk0
            have hceq : (0 + 1) * 2 ^ e = c := by simp [hck]
            rw [hceq]
            exact ihn _ (countBit1Interval_zero_lt e n (Nat.pos_of_ne_zero hn0))
          · have h2 : (k + 1) * 2 ^ e < c := by
              have := Nat.two_pow_pos e
              have hk1 : 1 ≤ k := by omega
              rw [hck]; nlinarith
            exact ihc ((k + 1) * 2 ^ e) h2 _

/-- Row `r = 1`: every `M_{1,c}(n)` has spectrum in `GF(4)`. -/
lemma pascalWindow_one_left_hasGF4Spectrum (c n : ℕ) :
    HasGF4Spectrum (pascalWindow 1 c n) := by
  induction c using Nat.strong_induction_on generalizing n with
  | h c ihc =>
    match c with
    | 0 => exact (hasGF4Spectrum_comm 1 0 n).mpr (pascalWindow_zero_left_hasGF4Spectrum 1 n)
    | 1 => exact (pascalWindow_one_one_hasGF4Spectrum_iff n).mpr (pascalWindow_zero_zero_hasGF4Spectrum (n + 1))
    | c + 2 =>
      obtain ⟨e, k, hck⟩ := exists_odd_mul_two_pow (by omega : 0 < c + 1)
      have hceq : c + 2 = 1 + (2 * k + 1) * 2 ^ e := by omega
      rw [hceq, pascalWindow_hasGF4Spectrum_bitDeletion, countBit0_one, countBit1_one, zero_add]
      have hlt : 1 + k * 2 ^ e < c + 2 := by
        have := Nat.two_pow_pos e; nlinarith
      exact ⟨ihc (1 + k * 2 ^ e) hlt _, pascalWindow_zero_left_hasGF4Spectrum ((k + 1) * 2 ^ e) _⟩

/-- Boundary theorem: if `r ≤ 1` or `c ≤ 1`, then `pascalWindow r c n` has spectrum in `GF(4)` for all `n`. -/
theorem pascalWindow_boundary_hasGF4Spectrum (r c n : ℕ) (h : r ≤ 1 ∨ c ≤ 1) :
    HasGF4Spectrum (pascalWindow r c n) := by
  rcases h with hr | hc
  · interval_cases r
    · exact pascalWindow_zero_left_hasGF4Spectrum c n
    · exact pascalWindow_one_left_hasGF4Spectrum c n
  · rw [hasGF4Spectrum_comm]
    interval_cases c
    · exact pascalWindow_zero_left_hasGF4Spectrum r n
    · exact pascalWindow_one_left_hasGF4Spectrum r n

/-! ## Section 5: Zero-Edge Invertibility and Nilpotence -/

/-- Lower-unitriangular binary submask matrix `(L_n)_{i, k} = [k &&& i = k]` over `ZMod 2`. -/
def pascalLower (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i k => if (k.1 &&& i.1) = k.1 then 1 else 0

lemma and_eq_self_le {k i : ℕ} (h : (k &&& i) = k) : k ≤ i := by
  have : ∀ a b : ℕ, (a &&& b) ≤ b := fun a b => Nat.and_le_right
  calc k = k &&& i := h.symm
    _ ≤ i := this k i

lemma pascalLower_det (n : ℕ) : (pascalLower n).det = 1 := by
  have hlt : (pascalLower n).BlockTriangular (fun i : Fin n => OrderDual.toDual i) := by
    intro i j hij
    simp only [pascalLower, Matrix.of_apply]
    have hgt : i < j := hij
    have hne : (j.1 &&& i.1) ≠ j.1 := by
      intro heq
      have := and_eq_self_le heq
      exact not_le.mpr hgt this
    simp [hne]
  rw [Matrix.det_of_isLowerTriangular (pascalLower n) hlt]
  exact Finset.prod_eq_one fun i _ => by
    simp [pascalLower]

lemma submask_sum_zmod2 (n m : ℕ) (hm : m < n) :
    (∑ k : Fin n, if (k.1 &&& m) = k.1 then (1 : ZMod 2) else 0) = if m = 0 then 1 else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.and_zero, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro k _ hk
      have hne : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hm0, ↓reduceIte]
    have hex : ∃ e : ℕ, m.testBit e = true := by
      by_contra hall
      simp only [not_exists, Bool.not_eq_true] at hall
      apply hm0
      apply Nat.eq_of_testBit_eq
      intro e
      simpa using hall e
    obtain ⟨e, he⟩ := hex
    let flip : ℕ → ℕ := fun k => k ^^^ (2 ^ e)
    have hflip_inv : ∀ k, flip (flip k) = k := fun k => by
      simp [flip, Nat.xor_assoc, Nat.xor_self]
    have hflip_ne : ∀ k, flip k ≠ k := by
      intro k h
      have hb := congrArg (·.testBit e) h
      simp only [flip, Nat.testBit_xor, Nat.testBit_two_pow_self] at hb
      cases k.testBit e <;> simp at hb
    have hflip_sub : ∀ k, (k &&& m) = k → (flip k &&& m) = flip k := by
      intro k hk
      apply Nat.eq_of_testBit_eq
      intro j
      have hkj := congrArg (·.testBit j) hk
      simp only [flip, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow] at hkj ⊢
      by_cases hje : e = j
      · subst hje; simp [he]
      · simp [hje, hkj]
    let S := Finset.univ.filter (fun k : Fin n => (k.1 &&& m) = k.1)
    have hsum_eq : (∑ k : Fin n, if (k.1 &&& m) = k.1 then (1 : ZMod 2) else 0) =
        ∑ _k ∈ S, (1 : ZMod 2) := by
      rw [← Finset.sum_filter]
    rw [hsum_eq]
    have hS_even : Even S.card := by
      have hgen : ∀ (T : Finset (Fin n)),
          (∀ k ∈ T, ∃ k' ∈ T, k'.1 = flip k.1) → Even T.card := by
        intro T
        induction T using Finset.strongInduction with
        | H T ih =>
          intro hcl
          by_cases hemp : T = ∅
          · simp [hemp]
          · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            obtain ⟨k', hk', hk'val⟩ := hcl k hk
            have hne : k' ≠ k := fun h => hflip_ne k.1 (by rw [← hk'val, h])
            let T' := (T.erase k).erase k'
            have hsub : T' ⊂ T := Finset.ssubset_iff_subset_ne.mpr
              ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),
               fun heq => (Finset.mem_erase.mp (Finset.mem_erase.mp (heq.symm ▸ hk)).2).1 rfl⟩
            have hcl' : ∀ x ∈ T', ∃ x' ∈ T', x'.1 = flip x.1 := by
              intro x hx
              rcases Finset.mem_erase.mp hx with ⟨h1, h2⟩
              rcases Finset.mem_erase.mp h2 with ⟨h3, h4⟩
              obtain ⟨x', hx', hx'val⟩ := hcl x h4
              refine ⟨x', Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hx'⟩⟩, hx'val⟩
              · intro heq; apply h3; apply Fin.ext
                calc x.1 = flip (flip x.1) := (hflip_inv x.1).symm
                  _ = flip x'.1 := by rw [hx'val]
                  _ = flip k'.1 := by rw [heq]
                  _ = k.1 := by rw [hk'val, hflip_inv]
              · intro heq; apply h1; apply Fin.ext
                calc x.1 = flip (flip x.1) := (hflip_inv x.1).symm
                  _ = flip x'.1 := by rw [hx'val]
                  _ = flip k.1 := by rw [heq]
                  _ = k'.1 := hk'val.symm
            have hT_eq : T = insert k (insert k' T') := by
              ext x; simp only [T', Finset.mem_insert, Finset.mem_erase]
              by_cases h1 : x = k <;> by_cases h2 : x = k' <;> simp_all
            have hm1 : k ∉ insert k' T' := by simp [T', Ne.symm hne]
            have hm2 : k' ∉ T' := by simp [T']
            rw [hT_eq, Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2]
            rcases ih T' hsub hcl' with ⟨t, ht⟩
            exact ⟨t + 1, by omega⟩
      refine hgen S fun k hk => ?_
      have hksub : (k.1 &&& m) = k.1 := (Finset.mem_filter.mp hk).2
      have hfksub : (flip k.1 &&& m) = flip k.1 := hflip_sub k.1 hksub
      have hfklt : flip k.1 < n := lt_of_le_of_lt (and_eq_self_le hfksub) hm
      exact ⟨⟨flip k.1, hfklt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfksub⟩, rfl⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rcases hS_even with ⟨t, ht⟩
    rw [ht, Nat.cast_add, zmod2_add_self]

lemma pascalLower_mul_transpose (n : ℕ) :
    pascalLower n * (pascalLower n)ᵀ = pascalWindow 0 0 n := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pascalLower, pascalWindow, Matrix.of_apply,
    add_zero]
  have hentry : ∀ k : Fin n,
      (if (k.1 &&& i.1) = k.1 then (1 : ZMod 2) else 0) *
      (if (k.1 &&& j.1) = k.1 then (1 : ZMod 2) else 0) =
      if (k.1 &&& (i.1 &&& j.1)) = k.1 then 1 else 0 := by
    intro k
    have hiff : ((k.1 &&& i.1) = k.1 ∧ (k.1 &&& j.1) = k.1) ↔ (k.1 &&& (i.1 &&& j.1)) = k.1 := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← Nat.and_assoc, h1, h2]
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro t
          have ht := congrArg (·.testBit t) h
          rw [Nat.testBit_and, Nat.testBit_and] at ht
          rw [Nat.testBit_and]
          revert ht
          cases k.1.testBit t <;> cases i.1.testBit t <;> cases j.1.testBit t <;> decide
        · apply Nat.eq_of_testBit_eq; intro t
          have ht := congrArg (·.testBit t) h
          rw [Nat.testBit_and, Nat.testBit_and] at ht
          rw [Nat.testBit_and]
          revert ht
          cases k.1.testBit t <;> cases i.1.testBit t <;> cases j.1.testBit t <;> decide
    by_cases h1 : (k.1 &&& i.1) = k.1 <;> by_cases h2 : (k.1 &&& j.1) = k.1
    · have h3 := hiff.mp ⟨h1, h2⟩; simp [h1, h2, h3]
    · have h3 : (k.1 &&& (i.1 &&& j.1)) ≠ k.1 := fun h => h2 (hiff.mpr h).2
      simp [h1, h2, h3]
    · have h3 : (k.1 &&& (i.1 &&& j.1)) ≠ k.1 := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, h3]
    · have h3 : (k.1 &&& (i.1 &&& j.1)) ≠ k.1 := fun h => h1 (hiff.mpr h).1
      simp [h1, h2, h3]
  simp_rw [hentry]
  have hlt : (i.1 &&& j.1) < n := lt_of_le_of_lt Nat.and_le_left i.2
  exact submask_sum_zmod2 n (i.1 &&& j.1) hlt

lemma pascalWindow_zero_zero_det (n : ℕ) : (pascalWindow 0 0 n).det = 1 := by
  rw [← pascalLower_mul_transpose, Matrix.det_mul, Matrix.det_transpose, pascalLower_det, one_mul]

lemma pascalWindow_zero_left_det (c n : ℕ) : (pascalWindow 0 c n).det = 1 := by
  induction c using Nat.strong_induction_on generalizing n with
  | h c ihc =>
    by_cases hc0 : c = 0
    · subst hc0; exact pascalWindow_zero_zero_det n
    · obtain ⟨e, k, hck⟩ := exists_odd_mul_two_pow (Nat.pos_of_ne_zero hc0)
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        by_cases hn0 : n = 0
        · subst hn0; exact Matrix.det_isEmpty
        · have hbd := pascalWindow_det_bitDeletion e 0 k n
          simp only [zero_add, countBit0_zero, countBit1_zero] at hbd
          rw [hck, hbd]
          have h1 : k * 2 ^ e < c := by
            have := Nat.two_pow_pos e; rw [hck]; nlinarith
          rw [ihc (k * 2 ^ e) h1 _, one_mul]
          by_cases hk0 : k = 0
          · subst hk0
            have hceq : (0 + 1) * 2 ^ e = c := by simp [hck]
            rw [hceq]
            exact ihn _ (countBit1Interval_zero_lt e n (Nat.pos_of_ne_zero hn0))
          · have h2 : (k + 1) * 2 ^ e < c := by
              have := Nat.two_pow_pos e
              have hk1 : 1 ≤ k := by omega
              rw [hck]; nlinarith
            exact ihc ((k + 1) * 2 ^ e) h2 _

/-- Zero-edge invertibility and nilpotence: if `r = 0` or `c = 0`, `det M = 1` and `(1 + M^3)^n = 0`. -/
theorem pascalWindow_zero_edge_det_and_nilpotent (r c n : ℕ) (h : r = 0 ∨ c = 0) :
    (pascalWindow r c n).det = 1 ∧ (1 + (pascalWindow r c n) ^ 3) ^ n = 0 := by
  have hdet : (pascalWindow r c n).det = 1 := by
    rcases h with rfl | rfl
    · exact pascalWindow_zero_left_det c n
    · rw [pascalWindow_det_comm]; exact pascalWindow_zero_left_det r n
  refine ⟨hdet, ?_⟩
  let M := pascalWindow r c n
  have hgf4 : HasGF4Spectrum M :=
    pascalWindow_boundary_hasGF4Spectrum r c n (by rcases h with rfl | rfl <;> omega)
  rcases hgf4 with ⟨a, b, d, hch⟩
  have ha0 : a = 0 := by
    by_contra hane
    have hev0 : M.charpoly.eval 0 = 0 := by
      rw [hch]
      simp [zero_pow hane]
    have hdet0 : M.charpoly.eval 0 = 1 := by
      change (Polynomial.evalRingHom (0 : ZMod 2)) M.charmatrix.det = 1
      rw [RingHom.map_det]
      have hm : (Polynomial.evalRingHom (0 : ZMod 2)).mapMatrix M.charmatrix = M := by
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, zmod2_charmatrix_eq]
        by_cases hij : i = j <;> simp [hij]
      rw [hm, hdet]
    rw [hev0] at hdet0
    exact zero_ne_one hdet0
  subst ha0
  simp only [pow_zero, one_mul] at hch
  have hdeg : b + 2 * d = n := by
    have hdn : M.charpoly.natDegree = n := by
      simp [Matrix.charpoly_natDegree_eq_dim]
    rw [hch] at hdn
    have hm1 : (X + 1 : (ZMod 2)[X]).Monic := by
      simpa using Polynomial.monic_X_add_C (1 : ZMod 2)
    have hm2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := isGF4Poly_monic isGF4Poly_quad
    have hd1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    have hd2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    rw [(hm1.pow b).natDegree_mul (hm2.pow d), hm1.natDegree_pow, hm2.natDegree_pow, hd1, hd2] at hdn
    omega
  have h1x3 : (1 + X ^ 3 : (ZMod 2)[X]) = (X + 1) * (X ^ 2 + X + 1) := by
    have hmul : (X + 1 : (ZMod 2)[X]) * (X ^ 2 + X + 1) =
        X ^ 3 + (X ^ 2 + X ^ 2) + (X + X) + 1 := by ring
    rw [hmul, zmod2_poly_add_self, zmod2_poly_add_self]; ring
  have hdvd : M.charpoly ∣ (1 + X ^ 3 : (ZMod 2)[X]) ^ n := by
    rw [hch, h1x3, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))
  rcases hdvd with ⟨q, hq⟩
  have haev := congrArg (Polynomial.aeval M) hq
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul] at haev
  simpa using haev

end PascalMod2Windows
