import PolydiscLean.TreePolynomial
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 1400000 in
theorem interior_embedding {d : ℕ} (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d) {p : ℝ} (hp : 0 < p)
    {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      K * polyHardy p (fun z => MvPolynomial.eval z Q))
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    (∫⁻ w, ‖f w‖ₑ ^ p ∂μ) ≤ K * polyHardy p f := by
  have hs : ∀ᵐ w ∂μ, w ∈ closedPolydisc d := hμ.mono fun w hw j => (hw j).le
  let D := fun n (w : Fin d → ℂ) => f (((radii n).val : ℂ) • w)
  have hc (n) : ContinuousOn (D n) (closedPolydisc d) := by
    apply hf.continuousOn.comp (continuous_const_smul _).continuousOn
    intro w hw j
    change ‖((radii n).val : ℂ) * w j‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radii n).property.1]
    exact (mul_le_of_le_one_right (radii n).property.1.le (hw j)).trans_lt (radii n).property.2
  let G := fun n w => ‖D n w‖ₑ ^ p
  have hm (n) : AEMeasurable (G n) μ := by
    have h := (hc n).aemeasurable (μ := μ) (measurableSet_polydiscCore d 1)
    rw [Measure.restrict_eq_self_of_ae_mem hs] at h
    exact h.eNorm.pow_const _
  have hb (n) : (∫⁻ w, G n w ∂μ) ≤ K * polyHardy p f := by
    refine (polynomial_measure_embedding_extend μ hs hp hK hpoly (hc n) ?_).trans
      (mul_le_mul' le_rfl (le_iSup (fun r : Radius =>
        ∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure d) (radii n)))
    obtain ⟨Q,hQ⟩ := holomorphic_dilation_uniform_mvPolynomial hf (radii n).property.1.le
      (radii n).property.2
    intro ε hε
    obtain ⟨N,hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hQ ε hε).exists
    exact ⟨Q N,fun w hw => by simpa only [D,dist_eq_norm] using (hN w hw).le⟩
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
    (liminf_le_of_frequently_le' (.of_forall hb)))
  apply lintegral_mono_ae
  filter_upwards [hμ] with w hw
  have h : Tendsto (fun n => D n w) atTop (𝓝 (f w)) :=
    (hf w hw).continuousAt.tendsto.comp (polydisc_radial_dilation_tendsto w)
  exact (((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp h.eNorm).liminf_eq.ge

end
end PolydiscLean
