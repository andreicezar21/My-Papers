# The 5-Sparsity of Xⁿ − 1 over 𝔽₂

**Andrei Cezar Dragomir · November 2026 · preprint, not refereed**

📄 **[Read the paper (PDF)](paper/sparse5-F2.pdf)** · [LaTeX source](paper/sparse5-F2.tex)

Call Xⁿ − 1 *t-sparse* over 𝔽_q if each of its monic irreducible factors has at most t nonzero
coefficients. Over 𝔽₂ every irreducible polynomial other than X + 1 has an odd number of terms, so
after the 3-sparse case (Oliveira–Reis, Cheng) the first new level is t = 5.

**Theorem.** Write n = 2ᵏm with m odd. Then Xⁿ − 1 is 5-sparse over 𝔽₂ if and only if

  rad(m) ∈ {1, 3, 5, 7, 15, 21, 31, 73}.

In particular, the primes r with X^r − 1 5-sparse are exactly 3, 5, 7, 31 and 73. The prime 73 is
sporadic: ord₇₃(2) = 9, yet every factor of Φ₇₃ has weight 3 or 5.

The main tool is a cubing transform T, which sends the minimal polynomial of ζ to that of ζ³.
Every exponent produced by iterating T is a linear form in the exponents of the starting
polynomial, which turns the infinite problem into an exact, finite linear-algebra computation.
Primes of even order are handled by hand.

## What's here

| Path | Contents |
|---|---|
| [`paper/`](paper) | the preprint (PDF and LaTeX) |
| [`lean/`](lean) | Lean 4 + Mathlib formalization of the algebraic core: no `sorry`, standard axioms only |
| [`scripts/`](scripts) | the exact enumeration, the brute-force cross-check and the FLINT factorization certificates |

### Lean (`lean/`)

Lean 4.33.0 with Mathlib `v4.33.0`. To build:

```bash
cd lean
lake exe cache get
lake build
```

| File | Contents |
|---|---|
| `SparseF2/Basic.lean` | `weight`, `IsSparse`, the lifting lemma `minpoly_eq_expand`, `weight_expand`, the gcd lemma, odd weight, reduction to the odd part of n |
| `SparseF2/Cubing.lean` | the cubing transform `cubeT`, `minpoly_cube` (M_{x³} = T(M_x)) and the `chain` theorem that feeds the computer search |
| `SparseF2/EvenCase.lean` | the even-order case table (core Lean only) |

**Not formalized:** the parametric enumeration, the factorization certificates and the order
computations. These are exact computations in `scripts/`.

### Scripts (`scripts/`)

Requirements: Python 3, `python-flint`, `sympy`, `scipy`. See [`scripts/README.md`](scripts/README.md) for
what each script checks. `families.py` is the exact enumeration (about 4 minutes in total).

## Acknowledgements

The computations, the Lean formalization and the first draft were produced with the assistance of
Claude (Anthropic); I checked and edited the results.
