import PolydiscLean.FaceLimit
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem small_test_le_collar {d : ℕ} (μ : Measure (Fin (d+1) → ℂ))
    {p s t : ℝ} (hp : 0 < p) (hst : s < 1-t) :
    oneCoordinateTestPowerConstantTotal μ p s ≤
    oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d+1) t)) p 1 := by
  let ν := μ.restrict (polydiscCore (d+1) t)
  apply iSup_mono
  intro j
  apply le_iInf
  intro M
  refine iInf_le (fun D : {D : ℝ≥0∞ // DiscWindowTestBound μ
    ((torusMeasure d).map boundaryValues) (fun w => w j) j.removeNth
    (fun f => ∃ Q : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w Q)
    p s D} => D.val) ⟨M.val, ?_⟩
  intro N a u v hs hpoly
  have hm := M.property N a u v (fun i => ⟨(hs i).1,(hs i).2.2,(hs i).2.2⟩) hpoly
  unfold testPower at hm ⊢
  have hv (w : Fin (d + 1) → ℂ) (hw : w ∈ polydiscCore (d + 1) t) (i : Fin N) :
      w j ∉ discWindow (a i) (u i) := by
    rintro ⟨⟨x, r⟩, hr, he⟩
    have hr0 : 0 ≤ r := (sub_nonneg.mpr (hs i).2.2).trans hr.2.1
    have hnorm : ‖w j‖ = r := by
      rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _, mul_one]
    have hwt : ‖w j‖ ≤ t := hw j
    linarith [hr.2.1, (hs i).2.1]
  have hcore := ae_restrict_mem (μ := μ) (measurableSet_polydiscCore (d + 1) t)
  have he : ∀ᵐ w ∂ν, (∑ i, ((fun z : Fin (d + 1) → ℂ => z j) ⁻¹'
      discWindow (a i) (u i)).indicator (fun z => ‖v i (j.removeNth z)‖ₑ ^ 2) w) ^ (p / 2) = 0 := by
    filter_upwards [hcore] with w hw
    have hi (i : Fin N) : w ∉ (fun z : Fin (d + 1) → ℂ => z j) ⁻¹' discWindow (a i) (u i) := hv w hw i
    simp only [indicator_of_notMem (hi _), sum_const_zero, ENNReal.zero_rpow_of_pos (half_pos hp)]
  unfold ν at he
  refine le_trans ?_ hm
  conv_lhs => rw [← restrict_polydiscCollar_add_core μ t,lintegral_add_measure,lintegral_congr_ae he,
    lintegral_zero,add_zero]


theorem small_test_zero {d : ℕ} (μ : Measure (Fin (d+1) → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+1)) {p : ℝ} (hp : 0 < p)
    (hz : collarPolynomialLimit μ p = 0) :
    Tendsto (oneCoordinateTestPowerConstantTotal μ p) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,hnec⟩ := necessity_bounded_of_poly_measure (d := d) hp
  have hlim : Tendsto (fun n => polynomialCollarPower μ p (radii n).val) atTop (𝓝 0) :=
    hz ▸ (show Tendsto _ _ (𝓝 (collarPolynomialLimit μ p)) from polynomialCollarPower_limit μ p)
  have hk : Tendsto (fun n => K * polynomialCollarPower μ p (radii n).val) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hK)
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge zero_le ha).elim, fun b hb => ?_⟩
  obtain ⟨n,hn,hf⟩ := (((tendsto_order.mp hk).2 b hb).and
    ((tendsto_order.mp hlim).2 ∞ ENNReal.zero_lt_top)).exists
  have ha := hnec (μ.restrict (polydiscCollar (d+1) (radii n).val)) (ae_restrict_of_ae hμ)
    hf.ne (polynomial_collar_embedding μ hμ hp _)
  filter_upwards [(eventually_lt_nhds (sub_pos.mpr (radii n).property.2)).filter_mono nhdsWithin_le_nhds] with s hs
  exact ((small_test_le_collar μ hp hs).trans ha).trans_lt hn

end
end PolydiscLean


