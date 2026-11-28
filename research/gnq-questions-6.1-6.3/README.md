# On Two Digit Patterns for Hou's Polynomial g_{n,q}: Answers to Questions 6.1 and 6.3 of Fernando–Kousik

> **Status** · Family 002 · ID 002-a · Version `v1` · Dated 24 November 2026 (on the paper) · Posted here 28 November 2026 · Refereed: no · Lean: none · CI: n/a

**Andrei Cezar Dragomir · November 2026 · preprint, not refereed**

📄 **[Read the paper (PDF)](paper/gnq-Q61-Q63.pdf)** · [LaTeX source](paper/gnq-Q61-Q63.tex)

Fernando and Kousik ([arXiv:2606.01037](https://arxiv.org/abs/2606.01037), Section 6) asked when
Hou's polynomial g_{n,q} permutes 𝔽_{qᵉ}. Throughout, q = 2ˢ ≥ 4 and e = 2k is even. They asked
this for two digit patterns:

- **Question 6.1:** n = (q − 1) + (q − 1)q^k + q^e;
- **Question 6.3:** n = 1 + (q − 1)q^k + (q − 1)q^e.

**Theorem (Q6.1, settled).** g_{n,q} is a permutation polynomial of 𝔽_{qᵉ} if and only if
either q = 4 and 4 | e, or e = 4 and q ≢ 3 (mod 5).

**Theorem (Q6.3).**
- g_{n,q} **is** a permutation polynomial when q = 4 and 4 | e.
- It is **not** one when:
  - e ≡ 2 (mod 4);
  - q ≥ 8 and e ≥ 8;
  - e = 4 and q ≡ 3 (mod 5);
  - e = 4 and 8 ≤ q ≤ 2³², by explicit collision certificates.
- **Still open:** e = 4 and q = 2ˢ with s ≥ 33 and s ≢ 3 (mod 4). Conjecture: never a permutation.

**Method.**
- An AGW-type reduction turns the question into a map on a subspace of dimension k + 1.
- For q = 4, two identities make that map injective.
- For q ≥ 8 and e ≥ 8, Weil's bound for additive character sums forces a collision.
- For e = 4, a Cayley transform z = v/(v + 1) turns the Q6.1 map into the power map
  z ↦ z^(−(q+2)) on the (q² + 1)-th roots of unity. Since gcd(q + 2, q² + 1) = gcd(q + 2, 5),
  everything comes down to q mod 5.

## What's here

| Path | Contents |
|---|---|
| [`paper/`](paper) | the preprint (PDF and LaTeX) |
| [`scripts/`](scripts) | the verification scripts and collision certificates; [`scripts/README.md`](scripts/README.md) maps each script to the claim it checks |

**Certificates.** `scripts/certificates_s4-22.json` and `scripts/certificates_s24-32.json` list
pairs x ≠ x′ in 𝔽_{q⁴} with g(x) = g(x′), for every 4 ≤ s ≤ 32 with s ≢ 3 (mod 4). Each entry
gives s, the modulus of GF(2^{4s}) as an integer bitmask, x, x′ and the common value. They can be
re-checked with `cert.py`. Requirements: Python 3, `numpy`, `sympy`.

## Cite

Please cite the version you used. The same entry is in [`CITATION.bib`](CITATION.bib).

```bibtex
@misc{dragomir2026gnq,
  author       = {Dragomir, Andrei Cezar},
  title        = {On Two Digit Patterns for {$g_{n,q}$}: Answers to {Questions} 6.1 and 6.3 of {Fernando} and {Kousik}},
  year         = {2026},
  month        = nov,
  howpublished = {\url{https://github.com/andreicezar21/My-Papers/tree/main/research/gnq-questions-6.1-6.3}},
  note         = {Preprint, not refereed. Version 1.}
}
```

## Acknowledgements

The computations and the first draft were produced with the assistance of Claude (Anthropic); I
checked and edited the results.
