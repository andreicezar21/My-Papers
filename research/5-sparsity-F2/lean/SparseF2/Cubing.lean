/-
  SparseF2.Cubing

  The cubing transform in characteristic 2.

  Write `f = g₀(X³) + X·g₁(X³) + X²·g₂(X³)` and put
      `T f = g₀³ + X·g₁³ + X²·g₂³ + X·g₀g₁g₂`.
  Then `(T f)(X³) = f₀³ + f₁³ + f₂³ + f₀f₁f₂` where `fᵢ = Xⁱ gᵢ(X³)`, and
  * `cubeT_aeval`   : `f(x) = 0  ⇒  (T f)(x³) = 0`        (char 2)
  * `cubeT_monic`, `cubeT_natDegree` : `T f` is monic of the same degree as a monic `f`
  * `minpoly_cube`  : if `x^r = 1`, `r` prime `≠ 3`, then `M_{x³} = T (M_x)`.
  * `chain`         : the main bridge used by the computer search:
       if `X^r - 1` is 5-sparse over `𝔽₂` then all `M_{x^{3^j}}` have odd weight `≤ 5`,
       exponent-gcd `1`, and `M_{x^{3^{j+1}}} = T (M_{x^{3^j}})`.
-/
import SparseF2.Basic
import Mathlib.Tactic.LinearCombination

open Polynomial

namespace SparseF2

variable {R : Type*} [CommRing R]

/-- the `j`-th residue part: `coeff (part j f) n = coeff f (3n + j)`. -/
noncomputable def part (j : ℕ) (f : R[X]) : R[X] := contract 3 (divX^[j] f)

theorem coeff_iterate_divX (j : ℕ) (f : R[X]) (n : ℕ) :
    (divX^[j] f).coeff n = f.coeff (n + j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem coeff_part (j n : ℕ) (f : R[X]) : (part j f).coeff n = f.coeff (n * 3 + j) := by
  rw [part, coeff_contract (by norm_num), coeff_iterate_divX]

theorem coeff_X_mul' (p : R[X]) (k : ℕ) :
    (X * p).coeff k = if 1 ≤ k then p.coeff (k - 1) else 0 := by
  simpa using coeff_X_pow_mul' p 1 k

/-- Every polynomial splits into its three residue parts. -/
theorem decomp (f : R[X]) :
    f = expand R 3 (part 0 f) + X * expand R 3 (part 1 f) + X ^ 2 * expand R 3 (part 2 f) := by
  ext k
  simp only [coeff_add, coeff_X_mul', coeff_X_pow_mul', coeff_expand (show 0 < 3 by norm_num),
    coeff_part]
  split_ifs <;> simp only [add_zero, zero_add] <;>
    first
    | (exfalso; omega)
    | (congr 1; omega)

/-- The cubing transform. -/
noncomputable def cubeT (f : R[X]) : R[X] :=
  part 0 f ^ 3 + X * part 1 f ^ 3 + X ^ 2 * part 2 f ^ 3 + X * (part 0 f * part 1 f * part 2 f)

/-- The key identity: in characteristic two, `a + b + c = 0 ⇒ a³ + b³ + c³ + abc = 0`. -/
theorem cube_identity {A : Type*} [CommRing A] (h2 : (2 : A) = 0) {a b c : A}
    (h : a + b + c = 0) : a ^ 3 + b ^ 3 + c ^ 3 + a * b * c = 0 := by
  have hc : c = -(a + b) := by linear_combination h
  subst hc
  linear_combination (-2 * a * b * (a + b)) * h2

theorem cubeT_aeval {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] [CharP L 2]
    (f : K[X]) (x : L) (hx : aeval x f = 0) : aeval (x ^ 3) (cubeT f) = 0 := by
  rw [decomp f] at hx
  simp only [map_add, map_mul, map_pow, aeval_X, expand_aeval] at hx
  have key := cube_identity (CharTwo.two_eq_zero (R := L)) hx
  simp only [cubeT, map_add, map_mul, map_pow, aeval_X]
  linear_combination key

/-! ### `cubeT` of a monic polynomial is monic of the same degree -/

theorem natDegree_part_le (f : R[X]) (j : ℕ) (hj : j ≤ f.natDegree) :
    (part j f).natDegree ≤ (f.natDegree - j) / 3 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_part]
  apply coeff_eq_zero_of_natDegree_lt
  have : (f.natDegree - j) / 3 < n := by exact_mod_cast hn
  omega

theorem coeff_part_top (f : R[X]) :
    (part (f.natDegree % 3) f).coeff (f.natDegree / 3) = f.leadingCoeff := by
  rw [coeff_part, leadingCoeff]
  congr 1
  omega

private theorem natDegree_X_pow_mul_pow_le (p : R[X]) (i n : ℕ) (hp : p.natDegree ≤ n) :
    (X ^ i * p ^ 3).natDegree ≤ i + 3 * n := by
  calc (X ^ i * p ^ 3).natDegree ≤ (X ^ i : R[X]).natDegree + (p ^ 3).natDegree :=
        natDegree_mul_le
    _ ≤ i + 3 * p.natDegree := add_le_add (natDegree_X_pow_le i) natDegree_pow_le
    _ ≤ i + 3 * n := by omega

/-- the three "diagonal" terms `Xʲ·gⱼ³` -/
private theorem term_le (f : R[X]) (j : ℕ) (hj : j ≤ 2) (_hd : 2 ≤ f.natDegree) :
    (X ^ j * part j f ^ 3).natDegree ≤ j + 3 * ((f.natDegree - j) / 3) :=
  natDegree_X_pow_mul_pow_le _ _ _ (natDegree_part_le f j (by omega))

private theorem coeff_term_ne (f : R[X]) (j : ℕ) (hj : j ≤ 2) (hd : 2 ≤ f.natDegree)
    (hne : j ≠ f.natDegree % 3) : (X ^ j * part j f ^ 3).coeff f.natDegree = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  have := term_le f j hj hd
  omega

private theorem coeff_term_eq (f : R[X]) (hd : 2 ≤ f.natDegree) :
    (X ^ (f.natDegree % 3) * part (f.natDegree % 3) f ^ 3).coeff f.natDegree =
      f.leadingCoeff ^ 3 := by
  rw [coeff_X_pow_mul', if_pos (Nat.mod_le _ _)]
  have h1 : f.natDegree - f.natDegree % 3 = 3 * (f.natDegree / 3) := by omega
  rw [h1, coeff_pow_of_natDegree_le, coeff_part_top]
  have := natDegree_part_le f (f.natDegree % 3) (by omega)
  omega

private theorem mixed_le (f : R[X]) (hd : 2 ≤ f.natDegree) :
    (X * (part 0 f * part 1 f * part 2 f)).natDegree < f.natDegree := by
  have h0 := natDegree_part_le f 0 (by omega)
  have h1 := natDegree_part_le f 1 (by omega)
  have h2 := natDegree_part_le f 2 (by omega)
  have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
  have hm1 : (part 0 f * part 1 f).natDegree ≤ (part 0 f).natDegree + (part 1 f).natDegree :=
    natDegree_mul_le
  have hm2 : (part 0 f * part 1 f * part 2 f).natDegree ≤
      (part 0 f * part 1 f).natDegree + (part 2 f).natDegree := natDegree_mul_le
  have hm3 : (X * (part 0 f * part 1 f * part 2 f)).natDegree ≤
      (X : R[X]).natDegree + (part 0 f * part 1 f * part 2 f).natDegree := natDegree_mul_le
  omega

theorem cubeT_natDegree_le (f : R[X]) (hd : 2 ≤ f.natDegree) :
    (cubeT f).natDegree ≤ f.natDegree := by
  have t0 := term_le f 0 (by omega) hd
  have t1 := term_le f 1 (by omega) hd
  have t2 := term_le f 2 (by omega) hd
  have m := mixed_le f hd
  simp only [pow_zero, one_mul, pow_one] at t0 t1
  unfold cubeT
  refine natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_ <;> omega

theorem coeff_cubeT_top (f : R[X]) (hd : 2 ≤ f.natDegree) :
    (cubeT f).coeff f.natDegree = f.leadingCoeff ^ 3 := by
  have hm : (X * (part 0 f * part 1 f * part 2 f)).coeff f.natDegree = 0 :=
    coeff_eq_zero_of_natDegree_lt (mixed_le f hd)
  unfold cubeT
  rw [coeff_add, coeff_add, coeff_add, hm, add_zero]
  have e0 : (part 0 f ^ 3).coeff f.natDegree = (X ^ 0 * part 0 f ^ 3).coeff f.natDegree := by
    simp
  have e1 : (X * part 1 f ^ 3).coeff f.natDegree = (X ^ 1 * part 1 f ^ 3).coeff f.natDegree := by
    simp
  rw [e0, e1]
  have hr : f.natDegree % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : f.natDegree % 3
  · rw [coeff_term_ne f 1 (by norm_num) hd (by omega), coeff_term_ne f 2 (by norm_num) hd
      (by omega), add_zero, add_zero, ← h, coeff_term_eq f hd]
  · rw [coeff_term_ne f 0 (by norm_num) hd (by omega), coeff_term_ne f 2 (by norm_num) hd
      (by omega), add_zero, zero_add, ← h, coeff_term_eq f hd]
  · rw [coeff_term_ne f 0 (by norm_num) hd (by omega), coeff_term_ne f 1 (by norm_num) hd
      (by omega), zero_add, zero_add, ← h, coeff_term_eq f hd]

theorem cubeT_monic_natDegree [Nontrivial R] {f : R[X]} (hf : f.Monic) (hd : 2 ≤ f.natDegree) :
    (cubeT f).Monic ∧ (cubeT f).natDegree = f.natDegree := by
  have hc : (cubeT f).coeff f.natDegree = 1 := by
    rw [coeff_cubeT_top f hd, hf.leadingCoeff, one_pow]
  have hdeg : (cubeT f).natDegree = f.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero (cubeT_natDegree_le f hd) (by rw [hc]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hc], hdeg⟩

/-! ### Minimal polynomials -/

section Field

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [CharP L 2]

/-- **Cubing lemma.** If `x ^ r = 1` with `r` a prime different from `3`, and `deg x ≥ 2`, then
`M_{x³} = T (M_x)`. -/
theorem minpoly_cube {x : L} {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) (hxr : x ^ r = 1)
    (hd : 2 ≤ (minpoly K x).natDegree) : minpoly K (x ^ 3) = cubeT (minpoly K x) := by
  have hx : IsIntegral K x := by
    refine ⟨X ^ r - 1, monic_X_pow_sub_C 1 hr.ne_zero, ?_⟩
    simp [hxr]
  obtain ⟨hmon, hdeg⟩ := cubeT_monic_natDegree (minpoly.monic hx) hd
  have h3 : ¬ r ∣ 3 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_three).1 h with h1 | h1
    · exact hr.one_lt.ne' h1
    · exact hr3 h1
  have hsame := minpoly_natDegree_pow_eq (K := K) hr hxr h3
  have hroot : aeval (x ^ 3) (cubeT (minpoly K x)) = 0 := cubeT_aeval _ _ (minpoly.aeval K x)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hx.pow 3)) hmon
    (minpoly.dvd K _ hroot) (by rw [hdeg, hsame])).symm

end Field

/-! ### The chain: what 5-sparsity of `X^r - 1` forces -/

section Chain

variable {L : Type*} [Field L] [Algebra (ZMod 2) L]

theorem charP_two_of_algebra : CharP L 2 := by
  have h2 : (2 : L) = 0 :=
    calc (2 : L) = algebraMap (ZMod 2) L 2 := (map_ofNat _ 2).symm
      _ = algebraMap (ZMod 2) L 0 := congrArg _ (by decide)
      _ = 0 := map_zero _
  exact CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2

/-- Facts about one element `y` with `y ^ r = 1`, `y ≠ 1` (`r` prime), under 5-sparsity. -/
theorem facts_of_sparse {y : L} {r : ℕ} (hr : r.Prime) (hyr : y ^ r = 1) (hy1 : y ≠ 1)
    (hsp : IsSparse (ZMod 2) r 5) :
    weight (minpoly (ZMod 2) y) ≤ 5 ∧ Odd (weight (minpoly (ZMod 2) y)) ∧
      2 ≤ (minpoly (ZMod 2) y).natDegree ∧
      ∀ g, 2 ≤ g → ∀ h : (ZMod 2)[X], minpoly (ZMod 2) y ≠ expand (ZMod 2) g h := by
  have hy : IsIntegral (ZMod 2) y := by
    refine ⟨X ^ r - 1, monic_X_pow_sub_C 1 hr.ne_zero, ?_⟩
    simp [hyr]
  have hdvd : minpoly (ZMod 2) y ∣ (X ^ r - 1 : (ZMod 2)[X]) :=
    minpoly.dvd _ _ (by simp [hyr])
  have hw := hsp _ (minpoly.irreducible hy) (minpoly.monic hy) hdvd
  have hC : (X ^ r - 1 : (ZMod 2)[X]) = X ^ r - C 1 := by rw [map_one]
  rw [hC] at hdvd
  -- degree ≥ 2: otherwise `y ∈ 𝔽₂`, i.e. `y = 0` or `y = 1`
  have hd2 : 2 ≤ (minpoly (ZMod 2) y).natDegree := by
    by_contra hlt
    have hpos := minpoly.natDegree_pos hy
    have h1 : (minpoly (ZMod 2) y).natDegree = 1 := by omega
    have hdeg1 : (minpoly (ZMod 2) y).degree = 1 := by
      rw [degree_eq_natDegree (minpoly.ne_zero hy), h1]; rfl
    obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (ZMod 2) y hdeg1
    have hc' : y = algebraMap (ZMod 2) L c := hc.symm
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · rw [map_zero] at hc'
      rw [hc', zero_pow hr.ne_zero] at hyr
      exact zero_ne_one hyr
    · rw [map_one] at hc'
      exact hy1 hc'
  -- degree < r
  have hdr : (minpoly (ZMod 2) y).natDegree < r := by
    have hle := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hr.pos 1)
    rw [natDegree_X_pow_sub_C] at hle
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · -- if `deg y = r` then `M_y = X^r - 1`, which has the root `1`: impossible
      exfalso
      have hmon := minpoly.monic hy
      have heq : minpoly (ZMod 2) y = X ^ r - 1 :=
        eq_of_monic_of_dvd_of_natDegree_le hmon (monic_X_pow_sub_C 1 hr.ne_zero) hdvd
          (by rw [natDegree_X_pow_sub_C, h]) |>.symm
      have hirr := minpoly.irreducible hy
      rw [heq] at hirr
      have h1 : (X - C (1 : ZMod 2)) ∣ (X ^ r - C 1 : (ZMod 2)[X]) := by
        rw [dvd_iff_isRoot]; simp
      obtain ⟨u, hu⟩ := h1
      rcases hirr.isUnit_or_isUnit hu with hu1 | hu1
      · exact not_isUnit_X_sub_C 1 hu1
      · have := natDegree_eq_zero_of_isUnit hu1
        have hdeg := congrArg natDegree hu
        rw [natDegree_X_pow_sub_C, natDegree_mul (X_sub_C_ne_zero 1) hu1.ne_zero,
          natDegree_X_sub_C, this] at hdeg
        have := hr.two_le
        omega
  refine ⟨hw, odd_weight_of_irreducible (minpoly.irreducible hy) hd2, hd2, ?_⟩
  intro g hg h heq
  exact not_minpoly_eq_expand hr hyr hdr hg h heq

/-- **Chain theorem.** Let `r ≠ 3` be prime and suppose `X ^ r - 1` is 5-sparse over `𝔽₂`.
Let `x` (in any field containing `𝔽₂`) satisfy `x ^ r = 1`, `x ≠ 1`, and put
`F j = M_{x^{3^j}}`. Then for every `j`:
`F (j+1) = cubeT (F j)`, `F j` has odd weight at most `5`, degree `≥ 2`, and its exponents
are not all divisible by any `g ≥ 2`. -/
theorem chain {x : L} {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) (hxr : x ^ r = 1) (hx1 : x ≠ 1)
    (hsp : IsSparse (ZMod 2) r 5) (j : ℕ) :
    minpoly (ZMod 2) (x ^ 3 ^ (j + 1)) = cubeT (minpoly (ZMod 2) (x ^ 3 ^ j)) ∧
      weight (minpoly (ZMod 2) (x ^ 3 ^ j)) ≤ 5 ∧
      Odd (weight (minpoly (ZMod 2) (x ^ 3 ^ j))) ∧
      ∀ g, 2 ≤ g → ∀ h : (ZMod 2)[X], minpoly (ZMod 2) (x ^ 3 ^ j) ≠ expand (ZMod 2) g h := by
  have := charP_two_of_algebra (L := L)
  set y := x ^ 3 ^ j with hydef
  have hyr : y ^ r = 1 := by rw [hydef, ← pow_mul, mul_comm, pow_mul, hxr, one_pow]
  have hy1 : y ≠ 1 := by
    intro hy
    -- `x` has order dividing `r` and `3^j`, which are coprime, so `x = 1`
    have hcop : Nat.Coprime (3 ^ j) r := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
      intro h
      rcases (Nat.dvd_prime Nat.prime_three).1 h with h1 | h1
      · exact hr.one_lt.ne' h1
      · exact hr3 h1
    have h1 : orderOf x ∣ 3 ^ j := orderOf_dvd_of_pow_eq_one hy
    have h2 : orderOf x ∣ r := orderOf_dvd_of_pow_eq_one hxr
    have h3 : orderOf x ∣ Nat.gcd (3 ^ j) r := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h3
    exact hx1 (orderOf_eq_one_iff.mp h3)
  obtain ⟨hw, hodd, hd2, hgcd⟩ := facts_of_sparse hr hyr hy1 hsp
  refine ⟨?_, hw, hodd, hgcd⟩
  have : x ^ 3 ^ (j + 1) = y ^ 3 := by rw [hydef, ← pow_mul, pow_succ]
  rw [this]
  exact minpoly_cube hr hr3 hyr hd2

end Chain

end SparseF2
