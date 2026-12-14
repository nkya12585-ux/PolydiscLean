import PolydiscLean.WindowPeak
import Mathlib.Analysis.SpecialFunctions.PolarCoord
open MeasureTheory Metric Real Set
open scoped ENNReal
namespace PolydiscLean

theorem cell_ball_subset {u z : ℂ} {t : ℝ} (ht : 0 < t) (hz : dist u z ≤ t/32) :
    ball u (t/16) ⊆ ball z (t/8) := by
  intro w hw
  rw [mem_ball] at hw ⊢
  linarith [dist_triangle w u z]

theorem cell_disc_interior {z : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : t/2 < 1-‖z‖) :
    closedBall z (t/8) ⊆ unitDisc := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  change ‖w‖ < 1
  linarith [norm_sub_norm_le w z]

theorem local_circle_square {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall z r)) :
    ‖f z‖^2 ≤ circleAverage (fun w => ‖f w‖^2) z r := by
  have h : DiffContOnCl ℂ (fun w => f w ^ 2) (ball z |r|) :=
    ((hf.pow 2).mono (by rw [abs_of_pos hr]; exact closure_ball_subset_closedBall)).diffContOnCl
  have e := h.circleAverage (R := r)
  have h' := norm_circleAverage_le_circleAverage_norm (f := fun w => f w ^ 2) (c := z) (R := r)
  rwa [e,norm_pow,show (fun w => ‖f w^2‖) = (fun w => ‖f w‖^2) by funext w; rw [norm_pow]] at h'
end PolydiscLean
