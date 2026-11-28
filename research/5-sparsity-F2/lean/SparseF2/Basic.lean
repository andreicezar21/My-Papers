/-
  SparseF2.Basic

  Definitions and the general lemmas behind the 5-sparse classification of
  `X^n - 1` over `𝔽₂`:

  * `weight`, `IsSparse`
  * `weight_expand`            : substituting `X ↦ X^H` does not change the weight
  * `minpoly_eq_expand`        : the lifting lemma `M_ζ(X) = M_{ζ^H}(X^H)`
  * `minpoly_natDegree_pow_eq` : `ζ` and `ζ^k` have the same degree if `ord ζ` is a prime not
                                 dividing `k`
  * `not_minpoly_eq_expand`    : the exponents of `M_ζ` have gcd `1`
  * `odd_weight_of_irreducible`: irreducible binary polynomials of degree `≥ 2` have odd weight
  * `IsSparse.of_dvd`, `isSparse_two_mul_iff` : only the odd part of `n` matters
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open Polynomial

namespace SparseF2

section Defs

variable {R : Type*} [Semiring R]

/-- The weight of a polynomial: its number of nonzero coefficients. -/
noncomputable def weight (f : R[X]) : ℕ := f.support.card

/-- `X ^ n - 1` is `t`-sparse over the field `K` if every monic irreducible factor
has weight at most `t`. -/
def IsSparse (K : Type*) [Field K] (n t : ℕ) : Prop :=
  ∀ f : K[X], Irreducible f → f.Monic → f ∣ (X ^ n - 1 : K[X]) → weight f ≤ t

end Defs

/-! ### Substitution `X ↦ X ^ H` preserves the weight -/

theorem support_expand {R : Type*} [CommSemiring R] {p : ℕ} (hp : 0 < p) (f : R[X]) :
    (expand R p f).support = f.support.image (· * p) := by
  ext n
  simp only [mem_support_iff, Finset.mem_image]
  constructor
  · intro h
    rw [coeff_expand hp] at h
    split_ifs at h with hd
    · exact ⟨n / p, h, Nat.div_mul_cancel hd⟩
    · exact absurd rfl h
  · rintro ⟨a, ha, rfl⟩
    rwa [coeff_expand_mul hp]

theorem weight_expand {R : Type*} [CommSemiring R] {p : ℕ} (hp : 0 < p) (f : R[X]) :
    weight (expand R p f) = weight f := by
  unfold weight
  rw [support_expand hp, Finset.card_image_of_injective _ (mul_left_injective₀ hp.ne')]

/-! ### The lifting lemma -/

section Lifting

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Lifting lemma.** If `[K(x):K] = H · [K(x^H):K]` then `M_x(X) = M_{x^H}(X^H)`. -/
theorem minpoly_eq_expand {x : L} (hx : IsIntegral K x) {H : ℕ} (hH : 0 < H)
    (hdeg : (minpoly K x).natDegree = H * (minpoly K (x ^ H)).natDegree) :
    minpoly K x = expand K H (minpoly K (x ^ H)) := by
  have hxH : IsIntegral K (x ^ H) := hx.pow H
  have hmon : (expand K H (minpoly K (x ^ H))).Monic := (minpoly.monic hxH).expand hH
  have hroot : aeval x (expand K H (minpoly K (x ^ H))) = 0 := by
    rw [expand_aeval, minpoly.aeval]
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hx) hmon
    (minpoly.dvd K x hroot) ?_).symm
  rw [natDegree_expand, hdeg]
  exact (mul_comm _ _).le

/-- Consequently the two minimal polynomials have the same weight. -/
theorem weight_minpoly_eq {x : L} (hx : IsIntegral K x) {H : ℕ} (hH : 0 < H)
    (hdeg : (minpoly K x).natDegree = H * (minpoly K (x ^ H)).natDegree) :
    weight (minpoly K x) = weight (minpoly K (x ^ H)) := by
  rw [minpoly_eq_expand hx hH hdeg, weight_expand hH]

/-- If `x ^ r = 1` with `r` prime and `r ∤ k`, then `x ^ k` generates the same field as `x`,
so it has the same degree. -/
theorem minpoly_natDegree_pow_eq {x : L} {r k : ℕ} (hr : r.Prime) (hxr : x ^ r = 1)
    (hk : ¬ r ∣ k) : (minpoly K (x ^ k)).natDegree = (minpoly K x).natDegree := by
  have hx : IsIntegral K x := by
    refine ⟨X ^ r - 1, monic_X_pow_sub_C 1 hr.ne_zero, ?_⟩
    simp [hxr]
  have hxk : IsIntegral K (x ^ k) := hx.pow k
  -- `x = (x^k)^j` for some `j`
  have hcop : Nat.Coprime k r := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hr).2 hk))
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hr.one_lt
  have hxj : (x ^ k) ^ j = x := by
    rw [← pow_mul, ← Nat.mod_add_div (k * j) r, hj, pow_add, pow_one, pow_mul, hxr, one_pow,
      mul_one]
  have hle : IntermediateField.adjoin K {x ^ k} = IntermediateField.adjoin K {x} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self K x) k
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h := pow_mem (IntermediateField.mem_adjoin_simple_self K (x ^ k)) j
      rwa [hxj] at h
  rw [← IntermediateField.adjoin.finrank hxk, ← IntermediateField.adjoin.finrank hx, hle]

/-- **gcd lemma.** If `x ^ r = 1` with `r` prime, then the exponents of `M_x` cannot all be
divisible by some `g ≥ 2` (unless `deg x ≤ 0`, impossible). -/
theorem not_minpoly_eq_expand {x : L} {r g : ℕ} (hr : r.Prime) (hxr : x ^ r = 1)
    (hdr : (minpoly K x).natDegree < r) (hg : 2 ≤ g) (h : K[X])
    (hfh : minpoly K x = expand K g h) : False := by
  have hx : IsIntegral K x := by
    refine ⟨X ^ r - 1, monic_X_pow_sub_C 1 hr.ne_zero, ?_⟩
    simp [hxr]
  have hdpos := minpoly.natDegree_pos hx
  have hg0 : 0 < g := by omega
  -- `g` divides the degree, so `g < r` and `r ∤ g`
  have hdeg : (minpoly K x).natDegree = h.natDegree * g := by rw [hfh, natDegree_expand]
  have hgr : ¬ r ∣ g := by
    intro hrg
    have hgle : g ≤ (minpoly K x).natDegree := by
      rw [hdeg]; exact Nat.le_mul_of_pos_left g (by
        rcases Nat.eq_zero_or_pos h.natDegree with h0 | h0
        · rw [hdeg, h0, zero_mul] at hdpos; exact absurd hdpos (lt_irrefl 0)
        · exact h0)
    exact absurd (Nat.le_of_dvd hg0 hrg) (by omega)
  have hsame := minpoly_natDegree_pow_eq (K := K) hr hxr hgr
  have hroot : aeval (x ^ g) h = 0 := by rw [← expand_aeval, ← hfh, minpoly.aeval]
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hfh; exact minpoly.ne_zero hx hfh
  have hle : (minpoly K (x ^ g)).natDegree ≤ h.natDegree :=
    natDegree_le_of_dvd (minpoly.dvd K _ hroot) hh0
  have hpos : 0 < h.natDegree := by
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | h0
    · rw [hdeg, h0, zero_mul] at hdpos; exact absurd hdpos (lt_irrefl 0)
    · exact h0
  have : h.natDegree * g > h.natDegree := by nlinarith
  omega

end Lifting

/-! ### Odd weight over `𝔽₂` -/

theorem eval_one_eq_weight (f : (ZMod 2)[X]) : f.eval 1 = (weight f : ZMod 2) := by
  rw [eval_eq_sum, Polynomial.sum_def, weight, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hne : f.coeff n ≠ 0 := mem_support_iff.mp hn
  simp only [one_pow, mul_one, Nat.cast_one]
  revert hne
  generalize f.coeff n = c
  revert c
  decide

/-- An irreducible polynomial over `𝔽₂` of degree at least `2` has an odd number of terms. -/
theorem odd_weight_of_irreducible {f : (ZMod 2)[X]} (hf : Irreducible f)
    (hdeg : 2 ≤ f.natDegree) : Odd (weight f) := by
  have hne : f.eval 1 ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ : X - C 1 ∣ f := dvd_iff_isRoot.mpr h0
    rcases hf.isUnit_or_isUnit hu with h | h
    · exact not_isUnit_X_sub_C 1 h
    · have hu0 : u.natDegree = 0 := natDegree_eq_zero_of_isUnit h
      have hX : (X - C (1 : ZMod 2)).natDegree = 1 := natDegree_X_sub_C 1
      have : f.natDegree = 1 := by
        rw [hu, natDegree_mul (X_sub_C_ne_zero 1) h.ne_zero, hX, hu0]
      omega
  rw [eval_one_eq_weight] at hne
  rcases Nat.even_or_odd (weight f) with he | ho
  · exact absurd ((ZMod.natCast_eq_zero_iff_even).mpr he) hne
  · exact ho

/-! ### Only the odd part of `n` matters -/

theorem IsSparse.of_dvd {K : Type*} [Field K] {n m t : ℕ} (h : IsSparse K n t) (hmn : m ∣ n) :
    IsSparse K m t := by
  intro f hf hmon hdvd
  obtain ⟨k, rfl⟩ := hmn
  refine h f hf hmon (hdvd.trans ?_)
  have := sub_dvd_pow_sub_pow ((X : K[X]) ^ m) 1 k
  simpa [← pow_mul] using this

theorem isSparse_two_mul_iff {n t : ℕ} :
    IsSparse (ZMod 2) (2 * n) t ↔ IsSparse (ZMod 2) n t := by
  constructor
  · intro h; exact h.of_dvd (dvd_mul_left n 2)
  · intro h f hf hmon hdvd
    have hsq : (X ^ (2 * n) - 1 : (ZMod 2)[X]) = (X ^ n - 1) ^ 2 := by
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq, one_pow, ← pow_mul,
        mul_comm]
    rw [hsq] at hdvd
    exact h f hf hmon (hf.prime.dvd_of_dvd_pow hdvd)

end SparseF2
