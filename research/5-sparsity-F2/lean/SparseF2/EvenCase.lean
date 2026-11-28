/-
  SparseF2.EvenCase  (core Lean only, no Mathlib)

  The combinatorial heart of the even-order theorem.

  For `f = 1 + X^a + X^m + X^(2m-a) + X^(2m)` over `𝔽₂`, the polynomial `T(f)(X^3)`
  has as support the values occurring an ODD number of times in the list `termsT E`,
  `E = [0, a, m, 2m-a, 2m]`:  all `2x+y` with `x, y` in the same residue class mod 3,
  and all `x+y+z` with `x, y, z` in the three different classes.

  Theorem `even_case`: if `m ≥ 7`, `0 < a < m` and `gcd(a, m) = 1`, then at least six distinct
  values occur an odd number of times, i.e. `T(f)` has weight `≥ 6`.
-/

namespace SparseF2

/-- The exponent list (with multiplicity) of `T(f)(X^3)` for `supp f = E`, over `𝔽₂`. -/
def termsT (E : List Nat) : List Nat :=
  let c := fun i => E.filter (fun x => x % 3 == i)
  ((c 0).flatMap fun x => (c 0).map fun y => 2 * x + y) ++
  ((c 1).flatMap fun x => (c 1).map fun y => 2 * x + y) ++
  ((c 2).flatMap fun x => (c 2).map fun y => 2 * x + y) ++
  ((c 0).flatMap fun x => (c 1).flatMap fun y => (c 2).map fun z => x + y + z)

/-- No coincidence `k·a = l·m` with `0 < k ≤ 6` when `m ≥ 7` and `gcd(a,m) = 1`. -/
theorem no_coinc {a m k l : Nat} (hm : 7 ≤ m) (hcop : Nat.Coprime a m) (hk : 0 < k)
    (hk6 : k ≤ 6) : k * a ≠ l * m := by
  intro h
  have hdvd : m ∣ k * a := ⟨l, by rw [h, Nat.mul_comm]⟩
  have hmk : m ∣ k := Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm hcop) hdvd
  have := Nat.le_of_dvd hk hmk
  omega

theorem not_both_div_three {a m : Nat} (hcop : Nat.Coprime a m) (ha : a % 3 = 0)
    (hm : m % 3 = 0) : False := by
  have h1 : 3 ∣ a := Nat.dvd_of_mod_eq_zero ha
  have h2 : 3 ∣ m := Nat.dvd_of_mod_eq_zero hm
  have h3 : 3 ∣ Nat.gcd a m := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  have := Nat.le_of_dvd (by decide) h3
  omega

theorem odd_of_count_one {L : List Nat} {v : Nat} (h : L.count v = 1) : L.count v % 2 = 1 := by
  rw [h]

/-- The conclusion of `even_case`: at least six distinct values of odd multiplicity. -/
def SixOdd (a m : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ 6 ≤ l.length ∧
    ∀ v ∈ l, (termsT [0, a, m, 2 * m - a, 2 * m]).count v % 2 = 1

set_option maxHeartbeats 4000000 in
theorem case_01 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 0) (rm : m % 3 = 1) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, a, 2 * a, 3 * a, 3 * m - a, 3 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_02 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 0) (rm : m % 3 = 2) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, a, 2 * a, 3 * a, 3 * m - a, 3 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_10 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 1) (rm : m % 3 = 0) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m, 2 * m, 4 * m, 5 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_11 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 1) (rm : m % 3 = 1) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m + 2 * a, 2 * m + a, 4 * m - a, 5 * m - 2 * a], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_12 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 1) (rm : m % 3 = 2) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m + a, 2 * m - a, 2 * m + 2 * a, 3 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_20 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 2) (rm : m % 3 = 0) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m, 2 * m, 4 * m, 5 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_21 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 2) (rm : m % 3 = 1) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m + a, 2 * m - a, 2 * m + 2 * a, 3 * m], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

set_option maxHeartbeats 4000000 in
theorem case_22 {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) (ra : a % 3 = 2) (rm : m % 3 = 2) : SixOdd a m := by
  have c21 := no_coinc (k := 2) (l := 1) hm hcop (by decide) (by decide)
  have c31 := no_coinc (k := 3) (l := 1) hm hcop (by decide) (by decide)
  have c32 := no_coinc (k := 3) (l := 2) hm hcop (by decide) (by decide)
  have c41 := no_coinc (k := 4) (l := 1) hm hcop (by decide) (by decide)
  have c42 := no_coinc (k := 4) (l := 2) hm hcop (by decide) (by decide)
  have c43 := no_coinc (k := 4) (l := 3) hm hcop (by decide) (by decide)
  have c51 := no_coinc (k := 5) (l := 1) hm hcop (by decide) (by decide)
  have c52 := no_coinc (k := 5) (l := 2) hm hcop (by decide) (by decide)
  have c53 := no_coinc (k := 5) (l := 3) hm hcop (by decide) (by decide)
  have c54 := no_coinc (k := 5) (l := 4) hm hcop (by decide) (by decide)
  have c61 := no_coinc (k := 6) (l := 1) hm hcop (by decide) (by decide)
  have c62 := no_coinc (k := 6) (l := 2) hm hcop (by decide) (by decide)
  have c63 := no_coinc (k := 6) (l := 3) hm hcop (by decide) (by decide)
  have c64 := no_coinc (k := 6) (l := 4) hm hcop (by decide) (by decide)
  have c65 := no_coinc (k := 6) (l := 5) hm hcop (by decide) (by decide)
  refine ⟨[0, 3 * a, m + 2 * a, 2 * m + a, 4 * m - a, 5 * m - 2 * a], ?_, by simp, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    repeat' apply And.intro
    all_goals omega
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := omega) only [termsT, List.filter_cons, List.filter_nil, beq_iff_eq, if_pos,
          if_neg, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
          List.cons_append, List.nil_append, List.append_nil, List.count_cons, List.count_nil,
          ↓reduceIte, Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceMod]

/-- **Even-order case table.** If `m ≥ 7`, `0 < a < m` and `gcd(a, m) = 1`, then at least six
distinct exponents occur an odd number of times in `T(f)(X³)` for
`f = 1 + X^a + X^m + X^(2m-a) + X^(2m)` over `𝔽₂`; i.e. `wt T(f) ≥ 6`. -/
theorem even_case {a m : Nat} (hm : 7 ≤ m) (ha : 0 < a) (ham : a < m)
    (hcop : Nat.Coprime a m) : SixOdd a m := by
  have hA : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hM : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hA with ra | ra | ra <;> rcases hM with rm | rm | rm
  · exact (not_both_div_three hcop ra rm).elim
  · exact case_01 hm ha ham hcop ra rm
  · exact case_02 hm ha ham hcop ra rm
  · exact case_10 hm ha ham hcop ra rm
  · exact case_11 hm ha ham hcop ra rm
  · exact case_12 hm ha ham hcop ra rm
  · exact case_20 hm ha ham hcop ra rm
  · exact case_21 hm ha ham hcop ra rm
  · exact case_22 hm ha ham hcop ra rm

end SparseF2
