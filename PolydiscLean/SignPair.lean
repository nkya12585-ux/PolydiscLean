import PolydiscLean.SignFlip
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

theorem pair_moment {u v a : E} (e : u-v = a+a) (n : ℕ) :
    ⟪a,u⟫ * ‖u‖^n - ⟪a,v⟫ * ‖v‖^n ≤
      2*(n+1:ℝ)*‖a‖^2 * (‖u‖^n + ‖v‖^n) := by
  have h : ⟪a,u⟫ - ⟪a,v⟫ = 2*‖a‖^2 := by
    rw [← inner_sub_right,e,inner_add_right,real_inner_self_eq_norm_sq,two_mul]
  have b : |‖u‖-‖v‖| ≤ 2*‖a‖ := by
    apply (abs_norm_sub_norm_le u v).trans
    rw [e,two_mul]
    exact norm_add_le _ _
  have q : max ‖u‖ ‖v‖ ^ n ≤ ‖u‖^n + ‖v‖^n := by
    rcases le_total ‖u‖ ‖v‖ with l|l
    · rw [max_eq_right l]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left l]; exact le_add_of_nonneg_right (by positivity)
  have m : ⟪a,v⟫ * (‖u‖^n - ‖v‖^n) ≤
      ‖a‖ * (n * (2 * ‖a‖) * (‖u‖^n + ‖v‖^n)) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a v) (abs_nonneg _)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (power_gap (norm_nonneg u) (norm_nonneg v) n).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left b (by positivity)) q (by positivity) (by positivity))
  have t := congrArg (fun r : ℝ => r * ‖u‖^n) h
  linarith [show 0 ≤ 2 * ‖a‖^2 * ‖v‖^n by positivity]

def score (x : ι → E) (n : ℕ) (i : ι) (s : ι → Bool) :=
  ⟪signed x s i, walk x s⟫ * ‖walk x s‖^n

theorem score_sum (x : ι → E) (s : ι → Bool) (n : ℕ) :
    ∑ i, score x n i s = ‖walk x s‖^(n+2) := by
  unfold score
  rw [← sum_mul,← sum_inner]
  change ⟪walk x s,walk x s⟫ * _ = _
  rw [real_inner_self_eq_norm_sq,pow_add,mul_comm]

theorem score_flip (x : ι → E) (s : ι → Bool) (i : ι) :
    score x 0 i s + score x 0 i (flipSign i s) = 2*‖x i‖^2 := by
  simp only [score,pow_zero,mul_one,signed_flip,inner_neg_left,← sub_eq_add_neg,
    ← inner_sub_right,walk_sub,inner_add_right,real_inner_self_eq_norm_sq,signed_norm,two_mul]

theorem score_bound (x : ι → E) (s : ι → Bool) (i : ι) (n : ℕ) :
    score x n i s + score x n i (flipSign i s) ≤
      2*(n+1:ℝ)*‖x i‖^2 * (‖walk x s‖^n + ‖walk x (flipSign i s)‖^n) := by
  simpa only [score,signed_flip,inner_neg_left,neg_mul,← sub_eq_add_neg,signed_norm]
    using pair_moment (walk_sub x s i) n
end
end PolydiscLean
