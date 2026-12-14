import PolydiscLean.PackRow
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem packMatrix {α : Type} (s : Finset α) (K : α → α → ℝ) (w t f : α → ℝ)
    (hk : ∀ i j, K i j = K j i) (hp : ∀ i j, 0 ≤ K i j)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 < t i) {C : ℝ}
    (h : ∀ i, ∑ j ∈ s, K i j * w j * t j ≤ C * t i) :
    ∑ i ∈ s, ∑ j ∈ s, w i * f i * (w j * f j) * K i j ≤
      C * ∑ i ∈ s, w i * (f i)^2 := by
  let F := fun i j => w i * (f i)^2 / t i * (K i j * w j * t j)
  have hu : ∑ i ∈ s, ∑ j ∈ s, F i j ≤ C * ∑ i ∈ s, w i * (f i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold F
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (h i)
      (div_nonneg (mul_nonneg (hw _) (sq_nonneg _)) (ht _).le)).trans_eq ?_
    have hi := ht i
    field_simp
  have he (i j) :
      w i * f i * (w j * f j) * K i j ≤ (F i j + F j i)/2 := by
    unfold F
    rw [hk j i]
    have hi := ht i
    have hj := ht j
    have hh := mul_nonneg (mul_nonneg (mul_nonneg (hw i) (hw j)) (hp i j))
      (sq_nonneg (f i*t j - f j*t i))
    field_simp
    nlinarith only [hh]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans ?_
  simp_rw [← sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  linarith

end
end PolydiscLean
