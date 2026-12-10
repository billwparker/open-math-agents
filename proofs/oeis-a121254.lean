import OMAStatements.S_oeis_a121254

/-!
# A121254: proof of `OMA.S_oeis_a121254.main`

`cnt n s t d` is the number of walks of `n` units from `s` ending at `t` with cost `d`. Counting by the first unit
gives `cnt (n+1) = step (cnt n)`, a linear recursion. A memoized table `tab` computes the same counts for `d ≤ 6`,
and the kernel checks once (`base`) that the counts at `n = 2..7` satisfy the polynomial
x²(x−1)(x²−3x+1)² = x⁷ − 7x⁶ + 17x⁵ − 17x⁴ + 7x³ − x². Linearity of `step` carries this to every `n`, so
`f n = circuits n 6` satisfies it too. Hence `difference f (n+3) = difference f (n+2)`, and with the first values
`difference f = 0`. The closed form, the series identity and the binomial form follow.
-/

namespace OMA.A121254Proof

open OMA.S_oeis_a121254

/-! ## Counting walks by their first unit -/

/-- Walks of `n` units from `s` that end at `t` with total cost `d`. -/
def cnt (n : ℕ) (s t : Pair) (d : ℕ) : ℕ := (walks n s).count (t, d)

/-- One unit step of the count recursion. -/
def step (F : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) : ℕ :=
  ((unitSteps s).map fun u => if u.2 ≤ d then F u.1 t (d - u.2) else 0).sum

lemma count_shift (L : List (Pair × ℕ)) (c : ℕ) (t : Pair) (d : ℕ) :
    (L.map fun v => (v.1, c + v.2)).count (t, d) = if c ≤ d then L.count (t, d - c) else 0 := by
  induction L with
  | nil => split_ifs <;> simp
  | cons a L ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : c ≤ d
    · simp only [h, if_true, beq_iff_eq, Prod.mk.injEq]
      congr 1
      by_cases h1 : a1 = t <;> by_cases h2 : a2 = d - c <;> simp [h1, h2] <;> omega
    · simp only [h, if_false, beq_iff_eq, Prod.mk.injEq, zero_add]
      split_ifs with h3
      · omega
      · rfl

lemma count_flatMap' {α β : Type} [BEq β] (l : List α) (f : α → List β) (x : β) :
    (l.flatMap f).count x = (l.map fun a => (f a).count x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.count_append, ih]

lemma cnt_succ (n : ℕ) : cnt (n + 1) = step (cnt n) := by
  funext s t d
  simp only [cnt, step, walks, count_flatMap', count_shift]

lemma cnt_zero (s t : Pair) (d : ℕ) : cnt 0 s t d = if s = t ∧ d = 0 then 1 else 0 := by
  simp only [cnt, walks, List.count_singleton, beq_iff_eq, Prod.mk.injEq]
  by_cases h1 : s = t <;> by_cases h2 : d = 0 <;> simp [h1, h2, eq_comm]

/-! ## Linearity of `step` -/

lemma sum_ite_add (l : List (Pair × ℕ)) (d : ℕ) (F G : Pair × ℕ → ℕ) :
    (l.map fun u => if u.2 ≤ d then F u + G u else 0).sum =
      (l.map fun u => if u.2 ≤ d then F u else 0).sum + (l.map fun u => if u.2 ≤ d then G u else 0).sum := by
  induction l with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring

lemma sum_ite_mul (l : List (Pair × ℕ)) (d a : ℕ) (F : Pair × ℕ → ℕ) :
    (l.map fun u => if u.2 ≤ d then a * F u else 0).sum = a * (l.map fun u => if u.2 ≤ d then F u else 0).sum := by
  induction l with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring

lemma step_add (F G : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) :
    step (fun s t d => F s t d + G s t d) s t d = step F s t d + step G s t d :=
  sum_ite_add _ d (fun u => F u.1 t (d - u.2)) (fun u => G u.1 t (d - u.2))

lemma step_mul (a : ℕ) (F : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) :
    step (fun s t d => a * F s t d) s t d = a * step F s t d :=
  sum_ite_mul _ d a (fun u => F u.1 t (d - u.2))

/-- `step` only looks at costs `≤ d`. -/
lemma step_congr (F G : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ)
    (h : ∀ u e, e ≤ d → F u t e = G u t e) : step F s t d = step G s t d := by
  unfold step
  congr 1
  apply List.map_congr_left
  intro u _
  split_ifs with hu
  · exact h _ _ (Nat.sub_le _ _)
  · rfl

/-! ## The memoized table and the kernel-checked certificate -/

abbrev Tab := List (List (List ℕ))

def look (T : Tab) (s t : Pair) (d : ℕ) : ℕ := ((T.getD s.val []).getD t.val []).getD d 0

def build (F : Pair → Pair → ℕ → ℕ) : Tab :=
  List.ofFn fun s : Pair => List.ofFn fun t : Pair => List.ofFn fun d : Fin 7 => F s t d.val

def tab : ℕ → Tab
  | 0 => build fun s t d => if s = t ∧ d = 0 then 1 else 0
  | n + 1 => build (step (look (tab n)))

lemma look_build (F : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) (hd : d ≤ 6) :
    look (build F) s t d = F s t d := by
  unfold look build
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.isLt, t.isLt, show d < 7 by omega, dite_true,
    Option.getD_some, Fin.eta]

lemma cnt_eq_tab (n : ℕ) : ∀ s t d, d ≤ 6 → cnt n s t d = look (tab n) s t d := by
  induction n with
  | zero => intro s t d hd; rw [cnt_zero, tab, look_build _ _ _ _ hd]
  | succ n ih =>
    intro s t d hd
    rw [cnt_succ, tab, look_build _ _ _ _ hd]
    exact step_congr _ _ _ _ _ fun u e he => ih u t e (le_trans he hd)

/-- The finite certificate: x²(x−1)(x²−3x+1)² annihilates the counts, checked on the table at n = 2..7. -/
theorem base : ∀ s t : Pair, ∀ d : Fin 7,
    7 * look (tab 3) s t d + 17 * look (tab 5) s t d + look (tab 7) s t d =
      look (tab 2) s t d + 17 * look (tab 4) s t d + 7 * look (tab 6) s t d := by
  decide +kernel

/-! ## The annihilating polynomial holds for every `n` -/

theorem annihilate (n : ℕ) : ∀ s t d, d ≤ 6 →
    7 * cnt (n + 3) s t d + 17 * cnt (n + 5) s t d + cnt (n + 7) s t d =
      cnt (n + 2) s t d + 17 * cnt (n + 4) s t d + 7 * cnt (n + 6) s t d := by
  induction n with
  | zero =>
    intro s t d hd
    simp only [Nat.zero_add]
    rw [cnt_eq_tab 3 s t d hd, cnt_eq_tab 5 s t d hd, cnt_eq_tab 7 s t d hd, cnt_eq_tab 2 s t d hd,
      cnt_eq_tab 4 s t d hd, cnt_eq_tab 6 s t d hd]
    exact base s t ⟨d, by omega⟩
  | succ n ih =>
    intro s t d hd
    have e : ∀ k, cnt (n + 1 + k) = step (cnt (n + k)) := fun k => by
      rw [show n + 1 + k = n + k + 1 by omega, cnt_succ]
    have k : ∀ j, cnt (n + 1 + j) s t d = step (cnt (n + j)) s t d := fun j => by rw [e j]
    have lhs : 7 * step (cnt (n + 3)) s t d + 17 * step (cnt (n + 5)) s t d + step (cnt (n + 7)) s t d =
        step (fun s t d => 7 * cnt (n + 3) s t d + 17 * cnt (n + 5) s t d + cnt (n + 7) s t d) s t d := by
      rw [step_add, step_add, step_mul, step_mul]
    have rhs : step (cnt (n + 2)) s t d + 17 * step (cnt (n + 4)) s t d + 7 * step (cnt (n + 6)) s t d =
        step (fun s t d => cnt (n + 2) s t d + 17 * cnt (n + 4) s t d + 7 * cnt (n + 6) s t d) s t d := by
      rw [step_add, step_add, step_mul, step_mul]
    have X := step_congr (fun s t d => 7 * cnt (n + 3) s t d + 17 * cnt (n + 5) s t d + cnt (n + 7) s t d)
      (fun s t d => cnt (n + 2) s t d + 17 * cnt (n + 4) s t d + 7 * cnt (n + 6) s t d) s t d
      fun u e he => ih u t e (le_trans he hd)
    have k2 := k 2; have k3 := k 3; have k4 := k 4; have k5 := k 5; have k6 := k 6; have k7 := k 7
    omega

/-! ## The sequence f n = circuits n 6 -/

lemma circuits_eq (n : ℕ) : circuits n 6 = ∑ s : Pair, (cnt n s s 6 : ℤ) := rfl

theorem f_annihilate (n : ℕ) :
    7 * circuits (n + 3) 6 + 17 * circuits (n + 5) 6 + circuits (n + 7) 6 =
      circuits (n + 2) 6 + 17 * circuits (n + 4) 6 + 7 * circuits (n + 6) 6 := by
  simp only [circuits_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  exact_mod_cast annihilate n s s 6 le_rfl

lemma circuits_tab (n : ℕ) : circuits n 6 = ∑ s : Pair, (look (tab n) s s 6 : ℤ) := by
  rw [circuits_eq]
  exact Finset.sum_congr rfl fun s _ => by rw [cnt_eq_tab n s s 6 le_rfl]

lemma f0 : circuits 0 6 = 0 := by rw [circuits_tab]; decide +kernel
lemma f1 : circuits 1 6 = 4 := by rw [circuits_tab]; decide +kernel
lemma f2 : circuits 2 6 = 16 := by rw [circuits_tab]; decide +kernel
lemma f3 : circuits 3 6 = 60 := by rw [circuits_tab]; decide +kernel
lemma f4 : circuits 4 6 = 208 := by rw [circuits_tab]; decide +kernel
lemma f5 : circuits 5 6 = 680 := by rw [circuits_tab]; decide +kernel
lemma f6 : circuits 6 6 = 2136 := by rw [circuits_tab]; decide +kernel

/-! ## Clause 1: the recurrence -/

theorem recurrence : ∀ n, difference (fun m => circuits m 6) n = 0 := by
  have shift : ∀ n, difference (fun m => circuits m 6) (n + 3) = difference (fun m => circuits m 6) (n + 2) := by
    intro n
    simp only [difference]
    have h := f_annihilate n
    simp only [show n + 3 + 4 = n + 7 by omega, show n + 3 + 3 = n + 6 by omega, show n + 3 + 2 = n + 5 by omega,
      show n + 3 + 1 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega]
    linear_combination h
  have d2 : difference (fun m => circuits m 6) 2 = 0 := by
    simp only [difference]; rw [f2, f3, f4, f5, f6]; norm_num
  intro n
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp only [difference] <;> norm_num [f0, f1, f2, f3, f4, f5]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => simpa using d2
    | succ k ih =>
      rw [show 2 + (k + 1) = k + 3 by omega, shift, show k + 2 = 2 + k by omega]
      exact ih (by omega)

/-! ## Clause 3: the closed form -/

lemma fib_step (n : ℕ) : (Nat.fib (2 * (n + 2) + 1) : ℤ) = 3 * Nat.fib (2 * (n + 1) + 1) - Nat.fib (2 * n + 1) := by
  have h1 : Nat.fib (2 * n + 3) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
  have h2 : Nat.fib (2 * n + 4) = Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := Nat.fib_add_two
  have h3 : Nat.fib (2 * n + 5) = Nat.fib (2 * n + 3) + Nat.fib (2 * n + 4) := Nat.fib_add_two
  have h0 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
  rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring, show 2 * (n + 1) + 1 = 2 * n + 3 by ring, h3, h2, h1]
  push_cast
  ring

lemma formula_recurrence : ∀ n, difference (formula 1) n = 0 := by
  intro n
  rcases n with _ | m
  · simp [difference, formula, stride]
    norm_num [Nat.fib_add_two]
  · simp only [difference, formula, stride]
    have d := fib_step (m + 2)
    have e := fib_step (m + 1)
    have g := fib_step m
    rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at d
    rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at e
    push_cast
    linear_combination (4 * (m + 5 : ℤ)) * d + (4 * (m + 5) * 3 - 24 * (m + 4) : ℤ) * e +
      ((4 * (m + 5) * 3 - 24 * (m + 4)) * 3 - 4 * (m + 5) + 44 * (m + 3) : ℤ) * g

theorem closed_form : (fun n => circuits n 6) = formula 1 := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | _ | m
    · rw [f0]; rfl
    · rw [f1]; simp [formula, stride]
    · rw [f2]; simp [formula, stride]; decide
    · rw [f3]; simp [formula, stride]; decide
    · show circuits (m + 4) 6 = formula 1 (m + 4)
      have h1 := recurrence m
      have h2 := formula_recurrence m
      simp only [difference] at h1 h2
      have e0 : circuits m 6 = formula 1 m := ih m (by omega)
      have e1 : circuits (m + 1) 6 = formula 1 (m + 1) := ih (m + 1) (by omega)
      have e2 : circuits (m + 2) 6 = formula 1 (m + 2) := ih (m + 2) (by omega)
      have e3 : circuits (m + 3) 6 = formula 1 (m + 3) := ih (m + 3) (by omega)
      linear_combination h1 - h2 + 6 * e3 - 11 * e2 + 6 * e1 - e0

/-! ## Clause 2: the series identity -/

theorem series_identity : series 6 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 =
    4 * PowerSeries.X * (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) := by
  have expand : series 6 * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 =
      series 6 - (6 : ℤ) • (series 6 * PowerSeries.X ^ 1) + (11 : ℤ) • (series 6 * PowerSeries.X ^ 2) -
        (6 : ℤ) • (series 6 * PowerSeries.X ^ 3) + series 6 * PowerSeries.X ^ 4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (4 * PowerSeries.X * (1 - 2 * PowerSeries.X + 2 * PowerSeries.X ^ 2) : S) =
      (4 : ℤ) • PowerSeries.X ^ 1 - (8 : ℤ) • PowerSeries.X ^ 2 + (8 : ℤ) • PowerSeries.X ^ 3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [expand, rhs]
  ext n
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow,
    series, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | m
  · simp [f0]
  · simp [f0, f1]
  · simp [f0, f1, f2]
  · simp [f0, f1, f2, f3]
  · have h := recurrence m
    simp only [difference] at h
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 by omega, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, show 4 ≤ m + 4 by omega, if_true, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega,
      show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega, show m + 4 ≠ 3 by omega, if_false]
    linear_combination h

/-! ## Clause 4: the binomial form -/

/-- ∑_{j ≤ m} C(m, j) F(j + r) = F(2m + r), by Pascal's rule. -/
lemma binom_fib (m : ℕ) : ∀ r, ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.fib (j + r) = Nat.fib (2 * m + r) := by
  induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    -- Pascal: sum over C(m+1, j) = sum C(m, j) F(j+r) + sum C(m, j) F(j+1+r)
    have key : ∑ j ∈ Finset.range (m + 1 + 1), (m + 1).choose j * Nat.fib (j + r) =
        ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.fib (j + r) +
          ∑ j ∈ Finset.range (m + 1), m.choose j * Nat.fib (j + (r + 1)) := by
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.choose_succ_succ', add_mul, Finset.sum_add_distrib, Nat.choose_zero_right, one_mul, zero_add]
      rw [Finset.sum_range_succ (fun x => m.choose (x + 1) * Nat.fib (x + 1 + r)) m, Nat.choose_succ_self, zero_mul,
        add_zero]
      rw [Finset.sum_range_succ' (fun j => m.choose j * Nat.fib (j + r)) m]
      simp only [Nat.choose_zero_right, one_mul, zero_add]
      have : ∀ x, x + 1 + r = x + (r + 1) := fun x => by omega
      simp only [this]
      ring
    rw [key, ih r, ih (r + 1), show 2 * (m + 1) + r = 2 * m + r + 2 by ring, Nat.fib_add_two,
      show 2 * m + (r + 1) = 2 * m + r + 1 by ring]

/-- ∑_k C(n+1, k) k F(k) = (n+1) F(2n+1), from k C(n+1, k) = (n+1) C(n, k−1). -/
lemma weighted (n : ℕ) : (∑ k ∈ Finset.range (n + 1 + 1), (n + 1).choose k * k * Nat.fib k) = (n + 1) * Nat.fib (2 * n + 1) := by
  rw [Finset.sum_range_succ']
  simp only [mul_zero, zero_mul, add_zero]
  have h : ∀ j, (n + 1).choose (j + 1) * (j + 1) * Nat.fib (j + 1) = (n + 1) * (n.choose j * Nat.fib (j + 1)) := by
    intro j
    rw [show (n + 1).choose (j + 1) * (j + 1) * Nat.fib (j + 1) = ((n + 1).choose (j + 1) * (j + 1)) * Nat.fib (j + 1) by ring]
    rw [show (n + 1).choose (j + 1) * (j + 1) = (n + 1) * n.choose j by
      have := Nat.add_one_mul_choose_eq n j; linarith]
    ring
  simp only [h, ← Finset.mul_sum, binom_fib n 1]

theorem binomial_form : ∀ n : ℕ, circuits n 6 = 4 * (weightedFib n : ℤ) := by
  intro n
  rw [show circuits n 6 = formula 1 n from congrFun closed_form n]
  rcases n with _ | n
  · simp [formula, weightedFib]
  · simp only [weightedFib, weighted n, formula, stride]; push_cast; ring

end OMA.A121254Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a121254.main :=
  ⟨OMA.A121254Proof.recurrence, OMA.A121254Proof.series_identity, OMA.A121254Proof.closed_form,
    OMA.A121254Proof.binomial_form⟩
