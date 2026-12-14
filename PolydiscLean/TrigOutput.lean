import PolydiscLean.PolyBound
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem trigPoisson_meas {f : Torus2 → ℂ} (hf : Continuous f) :
    Measurable (trigPoisson f) := by
  have hc := continuous_boundaryPoint
  have hm : Measurable (fun x : DiscPoint × Torus2 =>
      (productKernel x.1 x.2 : ℂ) * f x.2) := by
    unfold productKernel discPoisson
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := haar2)).measurable

variable {μ : Measure DiscPoint} {p : ℝ} {f g : Torus2 → ℂ}

theorem trigOutput_sub (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2) (hp : 0 < p)
    (hf : Continuous f) (hg : Continuous g) :
    trigOutput μ p (fun x => f x - g x) ≤ (2:ℝ≥0∞)^p *
      (trigOutput μ p f + trigOutput μ p g) := by
  unfold trigOutput
  rw [← lintegral_add_left ((trigPoisson_meas hf).eNorm.pow_const _),
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono_ae (hs.mono fun w hw => ?_)
  rw [trigPoisson_sub hw hf hg]
  exact (ENNReal.rpow_le_rpow eNorm_sub_le hp.le).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)

def OrientedBound (μ : Measure DiscPoint) (p : ℝ) (C : ℝ≥0∞) :=
  ∀ (d : Bool) (Q : DiscTest),
    (∫⁻ w, ‖MvPolynomial.eval (orientation d w) Q‖ₑ ^ p ∂μ) ≤
      C * polyHardy p (fun z => MvPolynomial.eval z Q)

theorem orientedBound_exists (h : PolyBound μ p) (h' : PolyBound (μ.map reflectFirst) p) :
    ∃ C, C ≠ ∞ ∧ OrientedBound μ p C := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := h'
  refine ⟨C+D,by finiteness,?_⟩
  intro d Q
  cases d
  · exact (hb Q).trans (mul_le_mul' (le_add_of_nonneg_right bot_le) le_rfl)
  · have ht := hd Q
    rw [lintegral_map ((mvPoly_eval_continuous Q).measurable.eNorm.pow_const _)
      reflectFirst_cont.measurable] at ht
    exact ht.trans (mul_le_mul' (le_add_of_nonneg_left bot_le) le_rfl)

theorem OrientedBound.quadrant {C : ℝ≥0∞} (h : OrientedBound μ p C)
    (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2) (hp : 0 < p) {d : Bool}
    (hf : TrigBand (fun a b => oriented d a ∧ 0 ≤ b) f) :
    trigOutput μ p f ≤ C * trigInput p f := by
  obtain ⟨Q,hQ,he⟩ := trig_repr hf
  have hi : trigInput p f = polyHardy p (fun w => MvPolynomial.eval w Q) := by
    rw [funext hQ,trigInput_eval hp d Q]
  rw [hi]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h d Q)
  filter_upwards [hs] with w hw
  rw [he _ hw]

theorem OrientedBound.opposite {C : ℝ≥0∞} (h : OrientedBound μ p C)
    (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2) (hp : 0 < p) {d : Bool}
    (hf : TrigBand (fun a b => oriented d a ∧ 0 ≤ b) (fun x => conj (f x))) :
    trigOutput μ p f ≤ C * trigInput p f := by
  simpa only [trigOutput,trigInput,trigPoisson_star,← ofReal_norm,Complex.norm_conj]
    using h.quadrant hs hp hf

end
end PolydiscLean
