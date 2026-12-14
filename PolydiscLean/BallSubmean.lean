import PolydiscLean.BallPolar
open MeasureTheory Metric Real Set
namespace PolydiscLean

theorem circleAverage_neg_pi (F : ℂ → ℝ) (z : ℂ) (r : ℝ) :
    circleAverage F z r = (2*π)⁻¹ * (∫ θ in Ioo (-π) π, F (circleMap z r θ)) := by
  rw [circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun θ => F (circleMap z r θ))]
  simp only [zero_add,smul_eq_mul]
  rw [show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]

theorem local_ball_square_zero {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    π * R^2 * ‖f 0‖^2 ≤ ∫ w in ball 0 R, ‖f w‖^2 := by
  let F := fun w : ℂ => ‖f w‖^2
  have hF : ContinuousOn F (closedBall 0 R) := hf.continuousOn.norm.pow _
  rw [polar_ball_integral F hR hF]
  let J := fun s : ℝ => ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ)
  let A := 2*π*‖f 0‖^2
  have hp : 0 < 2*π := by positivity
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 R) : s*A ≤ J s := by
    have q := local_circle_square hs.1 (hf.mono (closedBall_subset_closedBall hs.2.le))
    rw [circleAverage_neg_pi] at q
    have q' : ‖f 0‖^2 ≤ (∫ θ in Ioo (-π) π, F (circleMap 0 s θ))/(2*π) := by
      rw [div_eq_inv_mul]
      exact q
    have h := (le_div_iff₀ hp).mp q'
    unfold J A
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [F,mul_comm,mul_left_comm,mul_assoc] using h) hs.1.le
  have cj : Integrable J ((volume : Measure ℝ).restrict (Ioo 0 R)) := by
    let K := Icc (0:ℝ) R ×ˢ Icc (-π) π
    have cm : Continuous (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) := by
      simp only [circleMap_zero]
      fun_prop
    have m : MapsTo (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) K (closedBall 0 R) := by
      intro w hw
      rw [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hw.1.1]
      exact hw.1.2
    have h := (continuous_fst.continuousOn.mul (hF.comp cm.continuousOn m)).integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod isCompact_Icc)
    have hi := h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [IntegrableOn,← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  have ci : IntervalIntegrable (fun s : ℝ => s*A) volume 0 R :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have ci' : Integrable (fun s : ℝ => s*A) ((volume : Measure ℝ).restrict (Ioo 0 R)) :=
    ci.1.mono_set Ioo_subset_Ioc_self
  have e := setIntegral_mono_on ci' cj measurableSet_Ioo hpoint
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_mul_const,integral_id] at e
  convert e using 1
  unfold A
  ring
end PolydiscLean
