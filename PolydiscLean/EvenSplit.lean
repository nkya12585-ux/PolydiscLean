import PolydiscLean.ReflectFirst
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem even_diff (a b : ℂ) (M : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (k : ℕ) :
    ‖a^(k+1)-b^(k+1)‖ ≤ (k+1:ℝ)*M^k*‖a-b‖ := by
  have hp := (norm_nonneg _).trans ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a^(k+1+1)-b^(k+1+1) = a*(a^(k+1)-b^(k+1))+(a-b)*b^(k+1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow]
    refine (add_le_add (mul_le_mul ha ih (norm_nonneg _) hp)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _))).trans_eq ?_
    push_cast
    ring

def evenCost (k : ℕ) : ℝ := (2*(2*(k+1:ℝ))^(k+1))^2

theorem evenCost_pos (k : ℕ) : 0 < evenCost k := by unfold evenCost; positivity

theorem even_split (a b : ℂ) (k : ℕ) :
    ‖a^(k+1)-b^(k+1)‖^2 ≤ (‖a‖^(2*(k+1))+‖b‖^(2*(k+1)))/2 +
      evenCost k * ‖a-b‖^(2*(k+1)) := by
  let M := max ‖a‖ ‖b‖
  have ha : ‖a‖ ≤ M := le_max_left _ _
  have hb : ‖b‖ ≤ M := le_max_right _ _
  have hm : 0 ≤ M := (norm_nonneg _).trans ha
  have hp := evenCost_pos k
  by_cases h : 2*(k+1:ℝ)*‖a-b‖ ≤ M
  · have hu : ‖a^(k+1)-b^(k+1)‖ ≤ M^(k+1)/2 := by
      refine (even_diff a b M ha hb k).trans ?_
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left h (pow_nonneg hm k)]
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans
      (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [div_pow,← pow_mul,mul_comm (k+1) 2]
    unfold M
    rcases le_total ‖a‖ ‖b‖ with hh|hh
    · rw [max_eq_right hh]
      linarith [pow_nonneg (norm_nonneg a) (2*(k+1)),pow_nonneg (norm_nonneg b) (2*(k+1))]
    · rw [max_eq_left hh]
      linarith [pow_nonneg (norm_nonneg a) (2*(k+1)),pow_nonneg (norm_nonneg b) (2*(k+1))]
  · have hu : ‖a^(k+1)-b^(k+1)‖ ≤ 2*(2*(k+1:ℝ)*‖a-b‖)^(k+1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow,norm_pow,two_mul]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ha.trans (le_of_not_ge h)) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hb.trans (le_of_not_ge h)) _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    unfold evenCost
    rw [mul_pow (2*(k+1:ℝ)),← mul_assoc,mul_pow _ _ 2,← pow_mul ‖a-b‖,mul_comm (k+1) 2]

end
end PolydiscLean
