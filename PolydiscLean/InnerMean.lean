import Mathlib.Analysis.Complex.MeanValue
import PolydiscLean.Slices
open MeasureTheory Metric Real
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def small : Set ℂ := {z | ‖z‖ < 1/4}
def shift (θ : ℝ) := circleMap 0 (1/2) θ
def angles : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
theorem shift_norm (θ : ℝ) : ‖shift θ‖ = 1/2 := by
  rw [shift,norm_circleMap_zero,abs_of_pos (by norm_num)]
theorem mean_square {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDisc)
    {z : ℂ} (hz : z ∈ small) :
    ‖deriv g z‖ₑ ^ 2 ≤ ‖(2*π)⁻¹‖ₑ *
      ∫⁻ θ, ‖deriv g (z + shift θ)‖ₑ ^ 2 ∂angles := by
  have hd := hg.deriv (show IsOpen unitDisc from isOpen_lt continuous_norm continuous_const)
  have sub : closure (ball z |(1/2:ℝ)|) ⊆ unitDisc := by
    intro w hw
    have h := mem_closedBall.mp (closure_ball_subset_closedBall hw)
    rw [dist_eq_norm,abs_of_pos (by norm_num)] at h
    change ‖z‖ < 1/4 at hz
    change ‖w‖ < 1
    linarith [norm_sub_norm_le w z]
  have e := (show DiffContOnCl ℂ (fun w => deriv g w ^ 2) (ball z |(1/2:ℝ)|) from
    ((hd.pow 2).mono sub).diffContOnCl).circleAverage (R := 1/2)
  rw [Real.circleAverage,intervalIntegral.integral_of_le (by positivity)] at e
  rw [← enorm_pow,← e,enorm_smul]
  apply mul_le_mul' le_rfl
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono
  intro θ
  simp [angles,shift,circleMap,enorm_pow]
end
end PolydiscLean
