# My Papers

Mathematics preprints and supporting artifacts by Andrei Cezar Dragomir, a pure mathematics
student at the University of Waterloo. Each preprint comes with its LaTeX source, the scripts and
certificates used to check it, and, where one exists, a Lean 4 formalization. Website:
[andreicezar21.github.io/Website](https://andreicezar21.github.io/Website/). Contact:
andreicezar21@gmail.com.

## Navigating the collection

- [`CONTENTS.md`](CONTENTS.md): every manuscript in one table, with its family, ID, version,
  status and links.
- [`history.md`](history.md): the public release and revision log.
- [`lean/formalization.yaml`](lean/formalization.yaml): a catalogue of what is formally verified
  in Lean, and what is not.
- Families. Each line of work has a three-digit family number.
  - `001` Sparse irreducible factors of Xⁿ − 1:
    [`research/5-sparsity-F2/`](research/5-sparsity-F2)
  - `002` Hou's polynomial g_{n,q}, Fernando–Kousik Questions 6.1 and 6.3:
    [`research/gnq-questions-6.1-6.3/`](research/gnq-questions-6.1-6.3)
- [`papers/`](papers): older papers in probability and statistics. These are kept separate from
  the research preprints.

## Results

### 001-a · The 5-Sparsity of Xⁿ − 1 over 𝔽₂

23 November 2026 · v1

Writing n = 2ᵏm with m odd, Xⁿ − 1 is 5-sparse over 𝔽₂ (every monic irreducible factor has at
most five nonzero coefficients) if and only if rad(m) ∈ {1, 3, 5, 7, 15, 21, 31, 73}.

Status: preprint, not refereed. The algebraic core is formalized in Lean 4. The enumeration and
the certificates are checked by computer.

[PDF](research/5-sparsity-F2/paper/sparse5-F2.pdf) ·
[LaTeX](research/5-sparsity-F2/paper/sparse5-F2.tex) ·
[Lean](research/5-sparsity-F2/lean) ·
[Scripts](research/5-sparsity-F2/scripts) ·
[Cite](research/5-sparsity-F2/CITATION.bib)

### 002-a · On Two Digit Patterns for Hou's Polynomial g_{n,q}: Answers to Questions 6.1 and 6.3 of Fernando–Kousik

24 November 2026 · v1

Let q = 2ˢ ≥ 4 and let e be even. For the digit pattern of Question 6.1, g_{n,q} permutes 𝔽_{qᵉ}
exactly when q = 4 and 4 | e, or e = 4 and q ≢ 3 (mod 5). Question 6.3 is settled except for
e = 4 with q = 2ˢ, s ≥ 33 and s ≢ 3 (mod 4).

Status: preprint, not refereed. Question 6.3 is partly open. There is no Lean formalization.

[PDF](research/gnq-questions-6.1-6.3/paper/gnq-Q61-Q63.pdf) ·
[LaTeX](research/gnq-questions-6.1-6.3/paper/gnq-Q61-Q63.tex) ·
[Scripts and certificates](research/gnq-questions-6.1-6.3/scripts) ·
[Cite](research/gnq-questions-6.1-6.3/CITATION.bib)

## How the results were produced

These results were produced with Anthropic's Claude. Claude generated the proofs, the
verification scripts and the Lean code. TODO(Andrei): one sentence on your own role, e.g. which
problems you chose, how you directed the work, and what you checked yourself.

Both manuscripts are preprints and have not been refereed. Treat them as research data, not
established results. Corrections are welcome (see [Reporting errors](#reporting-errors)).

## Verification

| Result | Computational check | Lean status | Human review |
|---|---|---|---|
| 001-a | Exact parametric enumeration (`families.py`). Chain check of all isolated points, plus brute force for max E ≤ 80 (`check_points.py`). FLINT check of the cubing lemma against actual minimal polynomials, and prime certificates (`verify_flint.py`). Composite certificates and a global check for odd m ≤ 1200 (`verify_composite.py`). | Partial. Formalized: the weight and lifting lemmas, the cubing transform (`minpoly_cube`), the `chain` theorem that feeds the computer search, and the even-order case table (`even_case`). No `sorry`, `admit` or `axiom` in the source. Not formalized: the parametric enumeration, the FLINT factorization certificates, the order computations, and the statement of the main theorem as a whole. See [`lean/formalization.yaml`](lean/formalization.yaml). | Not refereed. TODO(Andrei): what you checked yourself. |
| 002-a | The simplified forms of g_{n,q} against the recurrence (`check_forms.py`). The reduced criterion against brute force on 7 pairs (q, e) (`reduced.py`). Scans of the criterion for e = 4 (s ≤ 12), e = 8 (s ≤ 6), e = 12 (s ≤ 3) and q = 4 (e ≤ 24) (`scan.py`). The q = 4 identities (`verify_q4.py`). The e = 4 power-map form (`mono.py`). Collision certificates: for every 4 ≤ s ≤ 32 with s ≢ 3 (mod 4), a pair x ≠ x′ in 𝔽_{q⁴} with g(x) = g(x′), re-checkable with `cert.py` (`certificates_s4-22.json`, `certificates_s24-32.json`). | None. | Not refereed. TODO(Andrei): what you checked yourself. |

Each folder's `scripts/README.md` maps every script to the claim it checks.

## Versions and citations

Revisions are posted as new versions (`v1`, `v2`, …). The files in a manuscript's `paper/`
folder are always the current version. When a revision is posted, the earlier files are kept in
`paper/v1/`, `paper/v2/`, …, so existing links keep working and old versions stay in the repo.
Every release, revision and confirmed erratum is logged in [`history.md`](history.md). Each
manuscript folder has a `CITATION.bib`.

## Reporting errors

Open a GitHub issue with the
[Erratum template](https://github.com/andreicezar21/My-Papers/issues/new?template=erratum.md).
It asks for the manuscript, the location (section or line), the claimed error and, if you have
one, a suggested fix. Confirmed errata are logged in [`history.md`](history.md) and fixed in a
new version.

## License

Papers and text are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Code, meaning the scripts and the Lean projects, is licensed under MIT. See [`LICENSE`](LICENSE)
for the details.
