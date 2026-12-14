import PolydiscLean.TrigRepr
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def PolyBound (μ : Measure DiscPoint) (p : ℝ) :=
  ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Q : DiscTest,
    (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      C * polyHardy p (fun w => MvPolynomial.eval w Q)

theorem OpenExample.polyBound {Φ W} (H : OpenExample Φ W) {p : ℝ} (hp : 2 ≤ p) :
    PolyBound ((torusMeasure 2).map W) p := by
  obtain ⟨C,hC,hb⟩ := H.bounds hp
  obtain ⟨σ,hσ,ht⟩ := H.limit
  refine ⟨C,hC,fun Q => ?_⟩
  rw [← hardy_pushforward_cofinal (by linarith : 0 < p) Φ W σ hσ H.meas.aemeasurable
    (fun w => MvPolynomial.eval w Q) (mvPoly_eval_continuous Q)
    ((differentiable_mvPolynomial_eval Q).comp_differentiableOn H.diff)
    (fun _ hw j => (H.maps hw j).le) ht]
  exact hb _ ((analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _))

theorem PolyBound.power {μ : Measure DiscPoint} {p : ℝ} (h : PolyBound μ p) (k : ℕ) :
    PolyBound μ (k*p) := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,fun Q => ?_⟩
  have hh := hb (Q^k)
  simp only [polyHardy,map_pow,eNorm_pow,← ENNReal.rpow_natCast_mul] at hh
  exact hh

theorem PolyBound.lift {μ : Measure DiscPoint} {p : ℝ} (hp : 0 < p) (h : PolyBound μ p) :
    ∃ q, 2 ≤ q ∧ PolyBound μ q := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/p)
  exact ⟨_,((div_lt_iff₀ hp).mp hk).le,h.power k⟩

def trigInput (p : ℝ) (f : Torus2 → ℂ) := ∫⁻ x, ‖f x‖ₑ ^ p ∂haar2

def trigOutput (μ : Measure DiscPoint) (p : ℝ) (f : Torus2 → ℂ) :=
  ∫⁻ w, ‖trigPoisson f w‖ₑ ^ p ∂μ

theorem trigInput_eval {p : ℝ} (hp : 0 < p) (d : Bool) (Q : DiscTest) :
    trigInput p (fun x => MvPolynomial.eval (orientation d (pairPoint x)) Q) =
      polyHardy p (fun w => MvPolynomial.eval w Q) := by
  have hm : MeasurePreserving MeasurableEquiv.finTwoArrow (torusMeasure 2) haar2 :=
    measurePreserving_finTwoArrow haar1
  have hf : Measurable (fun x => ‖MvPolynomial.eval (pairPoint x) Q‖ₑ ^ p) :=
    ((mvPoly_eval_continuous Q).comp pairPoint_cont).measurable.eNorm.pow_const _
  rw [hardy_closed_boundary (differentiable_mvPolynomial_eval Q).differentiableOn
    (mvPoly_eval_continuous Q).continuousOn hp]
  unfold trigInput
  simp_rw [orientation_point,gluePoint_ray]
  exact ((orientAngle_preserving d).lintegral_comp hf).trans (hm.lintegral_comp hf).symm

end
end PolydiscLean
