import OMAStatements.S_oeis_a121255

/-!
# A121255: proof of `OMA.S_oeis_a121255.main` (shortened)

`c n s t d` counts walks of `n` units from `s` to `t` of cost `d`; counting by the first unit gives
`c (n+1) = U (c n)`. A memoized table `T` agrees with `c` for costs ≤ 10, and the kernel checks once (`B`)
that x³(x−1)(x²−3x+1)² annihilates the table at n = 3..8. Linearity of `U` carries this to every `n` (`A`).
The closed form follows by strong induction from it and the matching identity for `formula 0` (`G`); the
recurrence follows from the closed form, and the series identity from the recurrence.
-/

open OMA.S_oeis_a121255 PowerSeries

namespace OMA.Q

def c (n : ℕ) (s t : Pair) (d : ℕ) : ℕ := (walks n s).count (t, d)

def U (F : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) : ℕ :=
  ((unitSteps s).map fun u => if u.2 ≤ d then F u.1 t (d - u.2) else 0).sum

lemma cs (L : List (Pair × ℕ)) (k : ℕ) (t : Pair) (d : ℕ) :
    (L.map fun v => (v.1, k + v.2)).count (t, d) = if k ≤ d then L.count (t, d - k) else 0 := by
  induction L with
  | nil => split_ifs <;> simp
  | cons a L ih => by_cases h : k ≤ d <;> by_cases e : a.1 = t <;> simp [List.count_cons, ih, h, e, Prod.ext_iff] <;> (try split_ifs) <;> omega

lemma cS (n : ℕ) : c (n + 1) = U (c n) := by
  funext s t d
  simp [c, U, walks, List.count_flatMap, cs, Function.comp_def]

/-- `U` is linear. -/
lemma L3 (a b e : ℕ) (F G H : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) :
    U (fun s t d => a * F s t d + b * G s t d + e * H s t d) s t d = a * U F s t d + b * U G s t d + e * U H s t d := by
  unfold U
  induction unitSteps s with
  | nil => simp
  | cons u l ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> ring

/-- `U` only reads costs `≤ d`. -/
lemma cg (F G : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) (h : ∀ u e, e ≤ d → F u t e = G u t e) :
    U F s t d = U G s t d := by
  unfold U
  congr 1
  apply List.map_congr_left
  intro u _
  split_ifs
  · exact h _ _ (Nat.sub_le _ _)
  · rfl

def look (T : List (List (List ℕ))) (s t : Pair) (d : ℕ) : ℕ := ((T.getD s.val []).getD t.val []).getD d 0

def bd (F : Pair → Pair → ℕ → ℕ) : List (List (List ℕ)) :=
  List.ofFn fun s : Pair => List.ofFn fun t : Pair => List.ofFn fun d : Fin 11 => F s t d.val

def T : ℕ → List (List (List ℕ))
  | 0 => bd (c 0)
  | n + 1 => bd (U (look (T n)))

lemma lb (F : Pair → Pair → ℕ → ℕ) (s t : Pair) (d : ℕ) (h : d ≤ 10) : look (bd F) s t d = F s t d := by
  simp only [look, bd, List.getD_eq_getElem?_getD, List.getElem?_ofFn, s.isLt, t.isLt, show d < 11 by omega,
    dite_true, Option.getD_some, Fin.eta]

lemma cT (n : ℕ) : ∀ s t d, d ≤ 10 → c n s t d = look (T n) s t d := by
  induction n with
  | zero => intro s t d h; rw [T, lb _ _ _ _ h]
  | succ n ih => intro s t d h; rw [cS, T, lb _ _ _ _ h]; exact cg _ _ _ _ _ fun u e he => ih u t e (by omega)

theorem B : ∀ s t : Pair, ∀ d : Fin 11,
    7 * look (T 4) s t d + 17 * look (T 6) s t d + 1 * look (T 8) s t d =
      1 * look (T 3) s t d + 17 * look (T 5) s t d + 7 * look (T 7) s t d := by
  decide +kernel

theorem A (n : ℕ) : ∀ s t d, d ≤ 10 →
    7 * c (n + 4) s t d + 17 * c (n + 6) s t d + 1 * c (n + 8) s t d =
      1 * c (n + 3) s t d + 17 * c (n + 5) s t d + 7 * c (n + 7) s t d := by
  induction n with
  | zero => intro s t d h; simp only [cT _ _ _ _ h]; exact B s t ⟨d, by omega⟩
  | succ n ih =>
    intro s t d h
    have k : ∀ j, c (n + 1 + j) = U (c (n + j)) := fun j => by rw [show n + 1 + j = n + j + 1 by omega, cS]
    rw [k, k, k, k, k, k, ← L3, ← L3]
    exact cg _ _ _ _ _ fun u e he => ih u t e (by omega)

lemma ct (n : ℕ) : circuits n 10 = ∑ s : Pair, (look (T n) s s 10 : ℤ) :=
  Finset.sum_congr rfl fun s _ => by rw [← cT n s s 10 le_rfl]; rfl

theorem fA (n : ℕ) :
    7 * circuits (n + 4) 10 + 17 * circuits (n + 6) 10 + circuits (n + 8) 10 =
      circuits (n + 3) 10 + 17 * circuits (n + 5) 10 + 7 * circuits (n + 7) 10 := by
  simp only [circuits, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by have := A n s s 10 le_rfl; simp only [one_mul] at this; exact_mod_cast this

lemma fs (n : ℕ) : (Nat.fib (2 * n + 4) : ℤ) = 3 * Nat.fib (2 * n + 2) - Nat.fib (2 * n) := by
  simp only [Nat.fib_add_two, show 2 * n + 4 = 2 * n + 2 + 2 by ring]
  push_cast
  ring

lemma fr : ∀ n, difference (formula 0) n = 0 := by
  rintro (_ | m)
  · decide
  · have d := fs (m + 2)
    have e := fs (m + 1)
    have g := fs m
    simp only [difference, formula, stride, show ∀ k, 2 * (m + k) = 2 * m + 2 * k by intro; ring] at *
    norm_num at d e g ⊢
    linear_combination (4 * (m + 5 : ℤ)) * d + (4 * (m + 5) * 3 - 24 * (m + 4) : ℤ) * e +
      ((4 * (m + 5) * 3 - 24 * (m + 4)) * 3 - 4 * (m + 5) + 44 * (m + 3) : ℤ) * g

theorem cf : (fun n => circuits n 10) = formula 0 := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h | h
    · interval_cases n <;> rw [ct] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      have p := fr (m + 4)
      have q := fr (m + 3)
      have r := fA m
      simp only [difference, Nat.add_assoc] at p q r
      norm_num at p q r
      have i := fun k (hk : k < 8) => ih (m + k) (by omega)
      linear_combination r - p + q - 7 * i 4 (by omega) - 17 * i 6 (by omega) + i 3 (by omega) +
        17 * i 5 (by omega) + 7 * i 7 (by omega)

theorem rc (n : ℕ) : difference (fun m => circuits m 10) n = 0 := by
  rw [cf]
  exact fr n

theorem si : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X ^ 2 * (2 - 3 * X) := by
  have ex : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = series 10 - (6 : ℤ) • (series 10 * X ^ 1) +
      (11 : ℤ) • (series 10 * X ^ 2) - (6 : ℤ) • (series 10 * X ^ 3) + series 10 * X ^ 4 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [ex, show (4 * X ^ 2 * (2 - 3 * X) : S) = (8 : ℤ) • X ^ 2 - (12 : ℤ) • X ^ 3 by
    simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_sub, map_add, map_zsmul, smul_eq_mul, coeff_mul_X_pow', coeff_X_pow, series, coeff_mk]
  have v : ∀ k, circuits k 10 = formula 0 k := fun k => congrFun cf k
  rcases n with _ | _ | _ | _ | m
  · simp [v, formula]
  · simp [v, formula, stride]
  · simp [v, formula, stride]
  · simp [v, formula, stride]; decide
  · have h := rc m
    simp only [difference] at h
    simp only [show m + 1 + 1 + 1 + 1 = m + 4 by omega, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
      show 3 ≤ m + 4 by omega, show 4 ≤ m + 4 by omega, if_true, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega,
      show m + 4 ≠ 2 by omega, show m + 4 ≠ 3 by omega, if_false]
    linear_combination h

end OMA.Q

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main := ⟨OMA.Q.rc, OMA.Q.si, OMA.Q.cf⟩
