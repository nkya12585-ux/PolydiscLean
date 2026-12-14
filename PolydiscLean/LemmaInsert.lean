import PolydiscLean.PairAxis
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem strip_image_embedding {J : Set Torus2} {u : Torus2 → DiscPoint}
    (hc : Continuous u) (hr : ∀ x, ‖u x‖ < 1)
    (h : ∀ Q, DiscUnit Q → stripMean J (discSq Q) u ≤ haar2.real J * insertBound)
    {f : DiscPoint → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc 2)) :
    (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂(haar2.restrict J).map u) ≤
      ENNReal.ofReal (haar2.real J * insertBound) * polyHardy 2 f := by
  let μ := (haar2.restrict J).map u
  have hm : ∀ᵐ w ∂μ, w ∈ polydisc 2 := by
    refine ae_map_iff hc.measurable.aemeasurable (isOpen_polydisc 2).measurableSet |>.mpr ?_
    exact Eventually.of_forall fun x => (pi_norm_lt_iff zero_lt_one).mp (hr x)
  refine interior_embedding μ hm (by norm_num : (0:ℝ) < 2) ENNReal.ofReal_ne_top ?_ hf
  have hu : polydiscCollar 2 (-1) = univ :=
    eq_univ_of_forall fun w => ⟨0,(by norm_num : (-1 : ℝ) < 0).trans_le (norm_nonneg _)⟩
  have hb : polynomialCollarPower μ 2 (-1) ≤ ENNReal.ofReal (haar2.real J * insertBound) := by
    unfold polynomialCollarPower
    rw [hu,Measure.restrict_univ]
    refine iSup_le fun Q => le_trans ?_ (ENNReal.ofReal_le_ofReal (h Q.val Q.property))
    unfold stripMean μ
    erw [lintegral_map ((mvPoly_eval_continuous Q.val).measurable.enorm.pow_const _) hc.measurable,
      ofReal_integral_eq_lintegral_ofReal (compact_integrable ((discSq_cont Q.val).comp hc))
        (Eventually.of_forall fun _ => sq_nonneg _)]
    refine (lintegral_congr fun x => ?_).le
    simp only [discSq,Function.comp_apply,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
      ENNReal.rpow_two] <;> rfl
  intro Q
  have ht := polynomial_collar_embedding μ (hm.mono fun _ hw j => (hw j).le)
    (by norm_num : (0:ℝ) < 2) (-1) Q
  rw [hu,Measure.restrict_univ] at ht
  exact ht.trans (mul_le_mul' hb le_rfl)

theorem lemma_insert {K : ℕ} (D : DiscProcess K) {p : DiscPoint → DiscPoint}
    (hp : PairPoly p) (hr : ∀ x, ‖p (pairPoint x)‖ < 1)
    {J : Set Torus2} (hj : PairStrip J) (h : ∀ x ∈ J, ‖p (pairPoint x)‖ ≤ 1/4)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q, PairPoly Q ∧ (∀ w, pairFixed w → Q w = p w) ∧ Q 0 = p 0 ∧
      fderiv ℂ Q 0 = fderiv ℂ p 0 ∧ (∀ w ∈ closedPolydisc 2, ‖Q w‖ < 1) ∧
      (∀ x ∉ J, dist (Q (pairPoint x)) (p (pairPoint x)) < η) ∧
      haar2.real J / 10 ≤ stripMean J D.χ (Q ∘ pairPoint) ∧
      ∀ f : DiscPoint → ℂ, AnalyticOnNhd ℂ f (polydisc 2) →
        (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂(haar2.restrict J).map (Q ∘ pairPoint)) ≤
          ENNReal.ofReal (haar2.real J * insertBound) * polyHardy 2 f := by
  obtain ⟨Q,hQ,h0,hq,ho,hm,hb⟩ := pairInsert_unit D hp hr hj h hη
  refine ⟨Q,hQ,h0,h0 _ (Or.inl rfl),pairAxis_deriv (hQ.diff _) (hp.diff _) ?_,
    fun _ hw => pairPoint_open hQ.diff hq hw,ho,hm,fun _ hf =>
      strip_image_embedding (hQ.diff.continuous.comp pairPoint_cont) hq hb hf⟩
  exact fun w _ hw => h0 w (hw.imp_right Or.inl)

end
end PolydiscLean

