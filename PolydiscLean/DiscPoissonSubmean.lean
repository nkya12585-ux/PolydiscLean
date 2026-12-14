import PolydiscLean.DiscTurnIntegral
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem discTurn_real {a : ℂ} (ha : ‖a‖ < 1) {g : Circle1 → ℝ} (hg : Continuous g) :
    (∫ x, g (discTurn a ha x) ∂haar1) = ∫ x, discPoisson a x * g x ∂haar1 := by
  have h := discTurn_integral ha ⟨fun x => g x,Complex.continuous_ofReal.comp hg⟩
  apply Complex.ofReal_injective
  simpa only [ContinuousMap.coe_mk,Complex.real_smul,← Complex.ofReal_mul,integral_complex_ofReal] using h

theorem discPoisson_submean {a : ℂ} (ha : ‖a‖ < 1) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {p : ℝ} (hp : 0 < p) :
    ‖f a‖^p ≤ ∫ x, discPoisson a x * ‖f (boundaryPoint x)‖^p ∂haar1 := by
  let F := f ∘ discShift a
  have hF : AnalyticOnNhd ℂ F (closedBall 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact fun z hz => (hf.analyticAt _).comp (discShift_diff ha z hz)
  have h := power_submean zero_lt_one hp hF
  rw [circleAverage_rot] at h
  have hc : Continuous (fun x => ‖f (boundaryPoint x)‖^p) :=
    (hf.continuous.comp continuous_boundaryPoint).norm.rpow_const (fun _ => Or.inr hp.le)
  rw [← discTurn_real ha hc]
  simpa only [F,Function.comp_apply,Complex.ofReal_one,one_mul,discShift_zero,discTurn_apply] using h

end
end PolydiscLean
