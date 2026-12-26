#!/usr/bin/env python3
"""Hermetic pure-stdlib GF(2) verification for windows-of-pascal-s-triangle-mod-2-touching-the.

Independently checks in exact zero-float binary arithmetic:
1. Kummer/Lucas mod-2 equivalence across 4,096 entries (r, c, i, j < 8) and the
   worked hand example matrix M_{0,1}(3) and its GF(4)-spectrum splitting.
2. Zero-edge invertibility (det = 1) and nilpotence ((I + M^3)^n = 0) across
   1,536 windows (n <= 24, c < 64) and P(n) = L L^T factorization.
3. All 640 boundary windows (r in {0, 1}, c <= 15, n <= 20) and 288 sporadic
   row-loop evaluations ((2, odd <= 15) and (3, 2 mod 4 <= 14), n <= 24;
   240 distinct non-boundary windows up to transposition).
4. Exact GF(8)/GF(128) non-GF(4) eigenvector certificates and minimality of
   first failing sizes at the three terminal diagonal obstructions (2, 2, 9),
   (3, 3, 19), and (5, 5, 13).
5. Complete first-failure grid on all 110 excluded pairs in 2 <= r <= c <= 16
   confirming max n* = 5q - 1 at (2, q) for q in {2, 4, 8, 16} (9, 19, 39, 79),
   additional maximizers (3, q - 1) for q in {4, 8, 16},
   plus adjacent pass/fail transitions (5q - 2 -> 5q - 1) at (2, 32) and (2, 64).
"""

from __future__ import annotations

# Standard Library
from functools import reduce
import math
from operator import xor
from pathlib import Path

# First Party
from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent


def window(r: int, c: int, n: int) -> list[int]:
    return [sum(1 << j for j in range(n) if ((i + r) & (j + c)) == 0) for i in range(n)]


def mul_gf2(a_mat: list[int], b_mat: list[int]) -> list[int]:
    out = []
    for row in a_mat:
        v = 0
        while row:
            lsb = row & -row
            v ^= b_mat[lsb.bit_length() - 1]
            row ^= lsb
        out.append(v)
    return out


def power2_gf2(a_mat: list[int], k: int) -> list[int]:
    for _ in range(k):
        a_mat = mul_gf2(a_mat, a_mat)
    return a_mat


def rank_gf2(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    rk = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                rk += 1
                break
    return rk


def spectrum_in_gf4(a_mat: list[int], n: int) -> bool:
    e = max(0, (n - 1).bit_length())
    p_mat = power2_gf2(a_mat, e)
    return p_mat == power2_gf2(p_mat, 2)


def is_good_pair(r: int, c: int) -> bool:
    a, b = (r, c) if r <= c else (c, r)
    if a <= 1:
        return True
    if a == 2 and (b % 2 == 1):
        return True
    if a == 3 and (b % 4 == 2):
        return True
    return False


def verify_kummer_and_zero_edge() -> dict[str, int]:
    kummer_entries = 0
    for r in range(8):
        for c in range(8):
            for i in range(8):
                for j in range(8):
                    lhs = math.comb(i + j + r + c, i + r) & 1
                    rhs = int(((i + r) & (j + c)) == 0)
                    assert lhs == rhs
                    kummer_entries += 1

    # Worked hand example M_{0,1}(3)
    w013 = window(0, 1, 3)
    assert w013 == [0b111, 0b010, 0b001]
    assert spectrum_in_gf4(w013, 3)

    # Zero-edge det = 1, (I + M^3)^n = 0, and P(n) = L L^T for n <= 24, c < 64
    zero_edge_pairs = 0
    for n in range(1, 25):
        p_mat = window(0, 0, n)
        lower = [
            sum(1 << k for k in range(n) if (k & i) == k)
            for i in range(n)
        ]
        lower_t = [
            sum(1 << j for j in range(n) if (i & j) == i)
            for i in range(n)
        ]
        assert mul_gf2(lower, lower_t) == p_mat
        for c in range(64):
            m_mat = window(0, c, n)
            assert rank_gf2(m_mat) == n
            assert spectrum_in_gf4(m_mat, n)
            zero_edge_pairs += 1

    return {
        'kummer_entries': kummer_entries,
        'zero_edge_pairs': zero_edge_pairs,
    }


def verify_boundary_and_sporadic() -> dict[str, int]:
    boundary_count = 0
    singular_r1 = 0
    for r in (0, 1):
        for c in range(16):
            for n in range(1, 21):
                m_mat = window(r, c, n)
                assert spectrum_in_gf4(m_mat, n)
                if r == 0:
                    assert rank_gf2(m_mat) == n
                elif rank_gf2(m_mat) < n:
                    singular_r1 += 1
                boundary_count += 1
    assert boundary_count == 640

    sporadic_count = 0
    for c in range(1, 16, 2):
        for n in range(1, 25):
            assert spectrum_in_gf4(window(2, c, n), n)
            sporadic_count += 1
    for c in range(2, 16, 4):
        for n in range(1, 25):
            assert spectrum_in_gf4(window(3, c, n), n)
            sporadic_count += 1
    assert sporadic_count == 288

    return {
        'boundary_windows': boundary_count,
        'boundary_r1_singular': singular_r1,
        'sporadic_windows': sporadic_count,
    }


def verify_terminal_eigenvectors() -> dict[str, int | str]:
    specs = [
        ('22', 2, (1 << 3) | (1 << 2) | 1),
        ('33', 3, (1 << 7) | (1 << 4) | (1 << 3) | (1 << 2) | 1),
        ('55', 5, (1 << 3) | (1 << 1) | 1),
    ]
    out: dict[str, int | str] = {}
    for tag, offset, modulus in specs:
        size = 1
        while spectrum_in_gf4(window(offset, offset, size), size):
            size += 1
        assert not spectrum_in_gf4(window(offset, offset, size), size)

        deg = modulus.bit_length() - 1
        order = 1 << deg

        def times_x(a: int, m: int = modulus, ord_: int = order) -> int:
            return (a << 1) ^ (m if a & (ord_ >> 1) else 0)

        def fmul(a: int, b: int, tx=times_x) -> int:
            prod = 0
            while b:
                if b & 1:
                    prod ^= a
                a = tx(a)
                b >>= 1
            return prod

        inv: dict[int, int] = {}
        for a in range(1, order):
            b = next((x for x in range(1, order) if fmul(a, x) == 1), 0)
            assert b != 0
            inv[a] = b
        assert times_x(times_x(times_x(2))) != 2

        # Solve (M + alpha*I) v = 0 over GF(2^deg) with alpha = x (bitmask 2)
        mat = [
            [
                (1 if ((offset + i) & (offset + j)) == 0 else 0) ^ (2 if i == j else 0)
                for j in range(size)
            ]
            for i in range(size)
        ]
        r = 0
        pivots: list[int] = []
        for col in range(size):
            piv = next((i for i in range(r, size) if mat[i][col] != 0), None)
            if piv is None:
                continue
            mat[r], mat[piv] = mat[piv], mat[r]
            sc = inv[mat[r][col]]
            mat[r] = [fmul(x, sc) for x in mat[r]]
            for i in range(size):
                if i != r and mat[i][col] != 0:
                    fac = mat[i][col]
                    mat[i] = [mat[i][k] ^ fmul(fac, mat[r][k]) for k in range(size)]
            pivots.append(col)
            r += 1
        free_cols = [c for c in range(size) if c not in pivots]
        assert len(free_cols) == 1 and free_cols[0] == size - 1
        vec = [0] * size
        vec[size - 1] = 1
        for row_idx, pcol in enumerate(pivots):
            vec[pcol] = mat[row_idx][size - 1]

        assert any(vec) and len(vec) == size
        for i in range(size):
            lhs = reduce(
                xor,
                (v for j, v in enumerate(vec) if ((offset + i) & (offset + j)) == 0),
                0,
            )
            assert lhs == times_x(vec[i])

        out[f'terminal_seed_{tag}_n'] = size
        out[f'eigvec_{tag}'] = '[' + ', '.join(str(x) for x in vec) + ']'

    return out


def verify_sharp_envelope() -> dict[str, int | str]:
    first_fail: dict[tuple[int, int], int] = {}
    excluded_count = 0
    for r in range(2, 17):
        for c in range(r, 17):
            if is_good_pair(r, c):
                continue
            excluded_count += 1
            found = None
            for n in range(1, 81):
                if not spectrum_in_gf4(window(r, c, n), n):
                    found = n
                    break
            assert found is not None
            first_fail[(r, c)] = found

    box_max: dict[int, int] = {}
    for q in (2, 4, 8, 16):
        mx = max(v for (_, c), v in first_fail.items() if c <= q)
        assert mx == 5 * q - 1
        assert first_fail[(2, q)] == 5 * q - 1
        box_max[q] = mx

    # Each lookup includes all smaller sizes, even if later sizes pass.
    ties = {}
    for q in (4, 8, 16):
        pair = (3, q - 1)
        assert first_fail[pair] == box_max[q]
        ties[f'tie_q{q}'] = f'({pair[0]}, {pair[1]})'

    # Verify sharp boundary transition at q = 32 (5*32 - 2 -> 5*32 - 1) and q = 64
    q32_fail = 5 * 32 - 1
    q32_pass = q32_fail - 1
    q64_fail = 5 * 64 - 1
    q64_pass = q64_fail - 1
    assert spectrum_in_gf4(window(2, 32, q32_pass), q32_pass)
    assert not spectrum_in_gf4(window(2, 32, q32_fail), q32_fail)
    assert spectrum_in_gf4(window(2, 64, q64_pass), q64_pass)
    assert not spectrum_in_gf4(window(2, 64, q64_fail), q64_fail)

    return {
        **ties,
        'excluded_pairs_le_16': excluded_count,
        'envelope_q2': box_max[2],
        'envelope_q4': box_max[4],
        'envelope_q8': box_max[8],
        'envelope_q16': box_max[16],
        'envelope_q32_pass': q32_pass,
        'envelope_q32': q32_fail,
        'envelope_q64_pass': q64_pass,
        'envelope_q64': q64_fail,
    }


def main() -> int:
    em = Emitter(HERE / 'numbers.json')

    r1 = verify_kummer_and_zero_edge()
    r2 = verify_boundary_and_sporadic()
    r3 = verify_terminal_eigenvectors()
    r4 = verify_sharp_envelope()

    for k, v in {**r1, **r2, **r3, **r4}.items():
        em.emit(k, v)

    em.save()
    print('ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
