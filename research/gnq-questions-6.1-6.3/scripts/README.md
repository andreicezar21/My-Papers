# Scripts for "Answers to Questions 6.1 and 6.3 of Fernando-Kousik"

Python 3, numpy, sympy (python-flint not needed). Field arithmetic is in `gf.py`
(log tables, m <= 26) and `cert.py` / `bigcert.py` (big-int and table-free).

| Script | What it checks |
| --- | --- |
| check_forms.py | simplified forms (1) of g_{n,q} against the recurrence |
| check_linear.py | Prop. 9: Psi3 = lam v + W, Psi1 = lam v + W + lam + 1, r = L(a) |
| reduced.py | Cor. 10 criterion; brute-force agreement on 7 (q,e) |
| scan.py | criterion for e=4 (s<=12), e=8 (s<=6), e=12 (s<=3), q=4 (e<=24) |
| verify_q4.py | q=4 identities: phi3 = tau^2(a+eps)+W, wp(phi3)=tau a^2, phi3(wa)=phi3(a)+1 |
| mono.py | e=4: psibar1 is z -> z^{-(q+2)} on mu_{q^2+1} |
| lamnorm.py | e=4: lambda^2 = N(a)/N(phi1(a)) (used only in remarks) |
| e4.py, crosscheck_B.py | the (alpha,x)-model and its value-level check against phi |
| birthday.py, fibre_search.py, bigcert.py | collision search for Q6.3 at e=4 |
| cert.py | lifts a collision to x != x' in F_{q^4} with g3(x)=g3(x') via the paper's S-formula |
| recur_check.py | re-checks the s=4,5 certificates with the defining recurrence |
| hermite.py | weight-3 Hermite test (nonzero exactly for s = 0 mod 4 in the tested range) |

Certificates: `certificates_s4-22.json`, `certificates_s24-32.json`
(fields: s, field_poly = modulus of GF(2^{4s}) as an integer bitmask, x, x_prime, g = common value).
