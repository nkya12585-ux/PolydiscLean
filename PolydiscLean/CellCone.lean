import PolydiscLean.LocalInput
open Metric Set
namespace PolydiscLean

theorem cell_in_cone {z : ℂ} {t c : ℝ} {η : Circle1} (ht : 0 < t) (hc : 16 ≤ c)
    (hz : t/2 < 1-‖z‖ ∧ 1-‖z‖ ≤ t)
    (hη : ‖z-boundaryPoint η‖ ≤ 5*t) :
    ball z (t/8) ⊆ cone c η := by
  intro w hw
  have b := (cell_band hz hw).1
  have h : ‖w-boundaryPoint η‖ ≤ ‖w-z‖ + ‖z-boundaryPoint η‖ := by
    rw [← show (w-z)+(z-boundaryPoint η)= w-boundaryPoint η by ring]
    exact norm_add_le _ _
  rw [mem_ball,dist_eq_norm] at hw
  refine ⟨show ‖w‖ < 1 by linarith,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1-‖w‖ by linarith)]
end PolydiscLean
