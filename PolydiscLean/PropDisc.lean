import PolydiscLean.DiscUnitBound
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem disc_image_embedding {R : ℝ} (hr : R < 1) {a : DiscPoint}
    {p : ℂ → DiscPoint} (hp : DiscTrial R a p)
    (h : ∀ Q, DiscUnit Q → discMean (discSq Q) p ≤ discBound)
    {f : DiscPoint → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc 2)) :
    (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂haar1.map (p ∘ boundaryPoint)) ≤
      ENNReal.ofReal discBound * polyHardy 2 f := by
  let μ := haar1.map (p ∘ boundaryPoint)
  have hc := hp.1.diff.continuous.comp continuous_boundaryPoint
  have hm : ∀ᵐ w ∂μ, w ∈ polydisc 2 := by
    refine ae_map_iff hc.measurable.aemeasurable (isOpen_polydisc 2).measurableSet |>.mpr ?_
    exact Eventually.of_forall fun x => (pi_norm_lt_iff zero_lt_one).mp
      ((hp.2.2 x).trans hr)
  refine interior_embedding μ hm (by norm_num : (0:ℝ) < 2) ENNReal.ofReal_ne_top ?_ hf
  have hu : polydiscCollar 2 (-1) = univ :=
    eq_univ_of_forall fun w => ⟨0,(by norm_num : (-1 : ℝ) < 0).trans_le (norm_nonneg _)⟩
  have hb : polynomialCollarPower μ 2 (-1) ≤ ENNReal.ofReal discBound := by
    unfold polynomialCollarPower
    rw [hu,Measure.restrict_univ]
    refine iSup_le fun Q => le_trans ?_ (ENNReal.ofReal_le_ofReal (h Q.val Q.property))
    unfold discMean μ
    erw [lintegral_map ((mvPoly_eval_continuous Q.val).measurable.enorm.pow_const _) hc.measurable,
      ofReal_integral_eq_lintegral_ofReal (compact_integrable (μ := haar1) ((discSq_cont Q.val).comp hc))
        (Eventually.of_forall fun _ => sq_nonneg _)]
    refine (lintegral_congr fun x => ?_).le
    simp only [discSq,Function.comp_apply,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
      ENNReal.rpow_two] <;> rfl
  intro Q
  have ht := polynomial_collar_embedding μ (hm.mono fun _ hw j => (hw j).le)
    (by norm_num : (0:ℝ) < 2) (-1) Q
  rw [hu,Measure.restrict_univ] at ht
  exact ht.trans (mul_le_mul' hb le_rfl)

theorem prop_disc {K : ℕ} (D : DiscProcess K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ a : DiscPoint, (∀ j, ‖a j‖ ≤ 1/4) →
      ∃ p, DiscTrial R a p ∧ (∀ z, ‖z‖ ≤ 1 → ‖p z‖ < R) ∧ 1/6 ≤ discMean D.χ p ∧
        (∀ Q, DiscUnit Q → discMean (discSq Q) p ≤ discBound) ∧
        ∀ f : DiscPoint → ℂ, AnalyticOnNhd ℂ f (polydisc 2) →
          (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂haar1.map (p ∘ boundaryPoint)) ≤
            ENNReal.ofReal discBound * polyHardy 2 f := by
  obtain ⟨ρ,hρ,hr⟩ := D.radius_exists
  obtain ⟨R,hR,hR'⟩ := exists_between hρ
  have hlo := (D.lower 0 K).trans_le (hr 0 (by positivity) K le_rfl)
  refine ⟨R,by linarith,hR',fun a ha => ?_⟩
  obtain ⟨p,hp,hχ,hq⟩ := D.unit_disc hr hR hR' ha
  refine ⟨p,hp,?_,hχ,hq,fun _ hf => disc_image_embedding hR' hp hq hf⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hp.1.diff.continuous.comp continuous_boundaryPoint).norm.continuousOn
  exact fun z hz => (disc_boundary_max hp.1.diff
    (fun y => hx (mem_univ y)) hz).trans_lt (hp.2.2 x)

end
end PolydiscLean

