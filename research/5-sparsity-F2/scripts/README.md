Requirements: python3, python-flint, sympy, scipy.

  python3 families.py 2 4        # trinomial-start families   (~5 s)
  python3 families.py 4 7        # pentanomial-start families (~4 min)
  python3 check_points.py 80     # chain check of all isolated points + brute force for max E <= 80
  python3 verify_flint.py        # cubing lemma vs actual minimal polynomials; prime certificates
  python3 verify_composite.py 1200   # composite certificates; global check for odd m <= 1200
  python3 paperdata.py; python3 evenforms.py   # tables of Section 4
