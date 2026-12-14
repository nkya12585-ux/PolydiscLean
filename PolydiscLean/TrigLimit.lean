import PolydiscLean.TrigDense
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

variable {f : ℕ → Torus2 → ℂ} {U : Set Torus2} (hu : IsOpen U)
    (hf : ∀ n, Continuous (f n)) (hb : ∀ n x, ‖f n x‖ ≤ 2)
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (U.indicator (fun _ => (1:ℂ)) x)))
include hf hb ht

theorem evenMass_limit (hu : IsOpen U) (k : ℕ) :
    Tendsto (fun n => evenMass k (f n)) atTop (𝓝 (haar2.real U)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := haar2)
    (F := fun n x => ‖f n x‖^(2*(k+1))) (f := U.indicator (fun _ => (1:ℝ)))
    (fun _ => (2:ℝ)^(2*(k+1))) (fun n => ((hf n).norm.pow _).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb n x) _)
    (Eventually.of_forall fun x => by
      by_cases hx : x ∈ U <;> simpa [hx] using (ht x).norm.pow (2*(k+1)))
  rw [integral_indicator hu.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at h
  exact h

theorem trigPoisson_limit {w : DiscPoint} (hw : w ∈ polydisc 2) :
    Tendsto (fun n => trigPoisson (f n) w) atTop
      (𝓝 (trigPoisson (U.indicator (fun _ => (1:ℂ))) w)) := by
  let g := fun x => (productKernel w x : ℂ)
  have hc : Continuous g := Complex.continuous_ofReal.comp (productKernel_cont hw)
  exact tendsto_integral_of_dominated_convergence (μ := haar2)
    (F := fun n x => g x * f n x) (f := fun x => g x * U.indicator (fun _ => (1:ℂ)) x)
    (fun x => ‖g x‖*2) (fun n => (hc.mul (hf n)).aestronglyMeasurable)
    (compact_integrable (hc.norm.mul continuous_const))
    (fun n => Eventually.of_forall fun x => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb n x) (norm_nonneg _))
    (Eventually.of_forall fun x => (ht x).const_mul _)

theorem trigOutput_limit {μ : Measure DiscPoint} (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    (p : ℝ) :
    trigOutput μ p (U.indicator (fun _ => (1:ℂ))) ≤
      liminf (fun n => trigOutput μ p (f n)) atTop := by
  have hm (n) : Measurable (fun w => ‖trigPoisson (f n) w‖ₑ ^ p) :=
    (trigPoisson_meas (hf n)).eNorm.pow_const _
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le (u := atTop) hm)
  filter_upwards [hs] with w hw
  exact ((ENNReal.continuous_rpow_const (y := p)).tendsto _ |>.comp
    (trigPoisson_limit hf hb ht hw).eNorm).liminf_eq.symm

end
end PolydiscLean
