import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PolydiscLean
open Finset

/-- Twice the total possible error in one coordinate before the last digit. -/
theorem prefix_bound (w : ℕ → ℤ) (D : ℤ) (hd : 0 ≤ D)
    (hw : ∀ j, 0 < w j) (step : ∀ j, (2*D+2)*w j ≤ w (j+1))
    (n : ℕ → ℤ) (hn : ∀ j, |n j| ≤ D) (k : ℕ) :
    2 * |∑ j ∈ range k, n j * w j| ≤ w k := by
  induction k with
  | zero => simpa using (hw 0).le
  | succ k ih =>
    rw [sum_range_succ]
    have he : |n k * w k| ≤ D * w k := by
      rw [abs_mul, abs_of_pos (hw k)]
      exact mul_le_mul_of_nonneg_right (hn k) (hw k).le
    linarith [abs_add_le (∑ j ∈ range k, n j * w j) (n k * w k), step k, hw k]

theorem last_positive (w : ℕ → ℤ) (D : ℤ) (hd : 0 ≤ D)
    (hw : ∀ j, 0 < w j) (step : ∀ j, (2*D+2)*w j ≤ w (j+1))
    (n : ℕ → ℤ) (hn : ∀ j, |n j| ≤ D) (k : ℕ) (hk : 0 < n k) :
    w k ≤ 2 * ∑ j ∈ range (k+1), n j * w j := by
  rw [sum_range_succ]
  have hh : 1 ≤ n k := hk
  have hm := mul_le_mul_of_nonneg_right hh (hw k).le
  linarith [prefix_bound w D hd hw step n hn k,
    neg_le_abs (∑ j ∈ range k, n j * w j)]

theorem opposite_signs (M N : ℕ → ℤ) (D : ℤ) (hd : 0 ≤ D)
    (hm : ∀ j, 0 < M j) (hn : ∀ j, 0 < N j)
    (sm : ∀ j, (2*D+2)*M j ≤ M (j+1)) (sn : ∀ j, (2*D+2)*N j ≤ N (j+1))
    (n : ℕ → ℤ) (hb : ∀ j, |n j| ≤ D) (k : ℕ) (hk : n k ≠ 0) :
    let x := ∑ j ∈ range (k+1), n j * M j
    let y := -(∑ j ∈ range (k+1), n j * N j)
    (M k ≤ 2*x ∧ N k ≤ -2*y) ∨ (M k ≤ -2*x ∧ N k ≤ 2*y) := by
  dsimp only
  rcases lt_or_gt_of_ne hk with h | h
  · have bn : ∀ j, |-n j| ≤ D := by simpa using hb
    have a := last_positive M D hd hm sm (fun j => -n j) bn k (neg_pos.mpr h)
    have b := last_positive N D hd hn sn (fun j => -n j) bn k (neg_pos.mpr h)
    simp only [neg_mul, sum_neg_distrib] at a b
    right
    constructor <;> linarith
  · left
    constructor
    · exact last_positive M D hd hm sm n hb k h
    · linarith [last_positive N D hd hn sn n hb k h]

end PolydiscLean
