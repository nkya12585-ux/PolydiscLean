import Mathlib.Analysis.Complex.JensenFormula
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
namespace PolydiscLean
theorem log_submean {f : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall z |r|)) (hz : f z ≠ 0) :
    log ‖f z‖ ≤ circleAverage (fun w => log ‖f w‖) z r := by
  rw [hf.circleAverage_log_norm hz]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro w
  by_cases hw : w ∈ closedBall z |r|
  · refine mul_nonneg (mod_cast hf.divisor_nonneg ..) ?_
    by_cases he : z = w
    · simp [he]
    have h : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    rw [mem_closedBall,dist_eq_norm',abs_of_pos hr] at hw
    rw [← div_eq_mul_inv]
    exact log_nonneg ((one_le_div h).mpr hw)
  · simp [hw]

theorem tangent_log {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    p * log x ≤ (exp 1)⁻¹ * x ^ p := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [zero_rpow hp.ne']
  rw [rpow_def_of_pos h, ← exp_neg, ← exp_add]
  linarith [add_one_le_exp (-1 + log x * p)]
theorem power_submean {f : ℂ → ℂ} {z : ℂ} {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hf : AnalyticOnNhd ℂ f (closedBall z |r|)) :
    ‖f z‖ ^ p ≤ circleAverage (fun w => ‖f w‖ ^ p) z r := by
  by_cases hz : f z = 0
  · rw [hz,norm_zero,zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg (fun _ _ => by positivity)
  have hn := norm_pos_iff.mpr hz
  let a := exp (1/p) / ‖f z‖
  have ha : 0 < a := by unfold a; positivity
  let g := fun w => (a:ℂ) * f w
  have hg : AnalyticOnNhd ℂ g (closedBall z |r|) := analyticOnNhd_const.mul hf
  have e (w) : ‖g w‖ = a * ‖f w‖ := by
    rw [show g w = (a:ℂ)*f w from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have ez : ‖g z‖ = exp (1/p) := (e z).trans (div_mul_cancel₀ _ hn.ne')
  have hgz := norm_pos_iff.mp (show 0 < ‖g z‖ by rw [ez]; positivity)
  let b := (exp 1)⁻¹ * a^p
  have hb : 0 < b := by unfold b; positivity
  have ident : b * ‖f z‖^p = p * log ‖g z‖ := by
    unfold b
    rw [mul_assoc,← Real.mul_rpow ha.le hn.le,← e,ez,Real.log_exp,← Real.exp_mul,
      one_div,inv_mul_cancel₀ hp.ne',inv_mul_cancel₀ (exp_pos _).ne',mul_inv_cancel₀ hp.ne']
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [ident]
  apply (mul_le_mul_of_nonneg_left (log_submean hr hg hgz) hp.le).trans
  change p • circleAverage (fun w => log ‖g w‖) z r ≤ b • circleAverage (fun w => ‖f w‖ ^ p) z r
  rw [← circleAverage_fun_smul,← circleAverage_fun_smul]
  apply circleAverage_mono
  · have hi : CircleIntegrable (fun w => log ‖g w‖) z r :=
      (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    unfold CircleIntegrable at *
    exact hi.const_mul _
  · apply ContinuousOn.circleIntegrable'
    exact (continuousOn_const (c := b)).smul (((hf.continuousOn.mono sphere_subset_closedBall).norm).rpow_const
      (fun w _ => Or.inr hp.le))
  · intro w _
    simp only [smul_eq_mul]
    apply (tangent_log hp (norm_nonneg (g w))).trans
    rw [e,Real.mul_rpow ha.le (norm_nonneg _),← mul_assoc]
end PolydiscLean
