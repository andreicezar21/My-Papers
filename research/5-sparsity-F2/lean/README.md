# SparseF2 — Lean 4 formalization for "The 5-sparsity of X^n − 1 over F_2"

Toolchain: Lean 4.33.0, Mathlib tag `v4.33.0`.

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

| File | Contents |
|---|---|
| `SparseF2/Basic.lean` | `weight`, `IsSparse`; lifting lemma `minpoly_eq_expand`; `weight_expand`; `minpoly_natDegree_pow_eq`; gcd lemma `not_minpoly_eq_expand`; `odd_weight_of_irreducible`; `IsSparse.of_dvd`, `isSparse_two_mul_iff` |
| `SparseF2/Cubing.lean` | cubing transform `cubeT`, `decomp`, `cube_identity`, `cubeT_aeval`, `cubeT_monic_natDegree`, `minpoly_cube` (M_{x^3} = T(M_x)), and the `chain` theorem used as input to the computer search |
| `SparseF2/EvenCase.lean` | core Lean only: `even_case`, the case table for primes of even order (weight of T(f) ≥ 6 for m ≥ 7) |

Not formalized: the exact parametric enumeration (`scripts/families.py`), the FLINT factorization
certificates, and the order computations (see Section 8 of the paper).
