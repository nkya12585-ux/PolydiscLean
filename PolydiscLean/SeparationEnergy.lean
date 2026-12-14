import PolydiscLean.CellAverage
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
theorem cell_point_chain {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} {u z v : ℂ}
    (hz : dist u z ≤ t/32) (hf : DifferentiableOn ℂ f (Metric.closedBall z (t/8))) :
    ‖f u * v‖^2 ≤ (256/t^2) * (‖v‖^2 * ∫ w in Metric.ball z (t/8), ‖f w‖^2 ∂areaMeasure) := by
  have h := cell_average_squared ht hz hf
  have k := mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
  rw [norm_mul,mul_pow]
  calc
    _ ≤ (256 * (‖v‖^2 * ∫ w in Metric.ball z (t/8), ‖f w‖^2 ∂areaMeasure))/t^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
      linear_combination k
    _ = _ := by ring
end
end PolydiscLean
