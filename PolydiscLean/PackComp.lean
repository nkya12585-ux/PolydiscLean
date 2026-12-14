import PolydiscLean.PackCollar
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d m : ℕ}

theorem packComp {Φ : (Fin m → ℂ) → Fin (d+1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d+1)))
    {W : Torus m → Fin (d+1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {q : ℝ} (hq : 1 ≤ q) (hf : schWindowSum ((torusMeasure m).map W) q ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    AnalyticHardyCompact m (d+1) p Φ ∧
    analyticCompPower p Φ ≤ packEmbeddingCost (d+1) q * schWindowSum ((torusMeasure m).map W) q ^ q⁻¹ := by
  let μ := (torusMeasure m).map W
  have hq' := zero_lt_one.trans_le hq
  obtain ⟨_,hc,hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  obtain ⟨ho,hs⟩ := (sch_sum_iff hq' μ hc).mp hf
  refine ⟨(analytic_compact_collar_iff hp hd hΦ hσ ht).mpr (packCollar ho hq hs hp),?_⟩
  let C := packEmbeddingCost (d+1) q * schWindowSum μ q ^ q⁻¹
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (packEmbeddingCost_finite _ hq')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf)
  have hpoly (Q : MvPolynomial (Fin (d+1)) ℂ) :
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w Q) := by
    have hQ := differentiable_mvPolynomial_eval Q
    have he := hpush p hp _ hQ.continuous hQ.differentiableOn
    exact he.le.trans ((packEmbedding ho hq hs hp hQ).trans
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (schCellSum_le μ hq') (by positivity))) le_rfl))
  have hb : C ∈ analyticCompBounds p Φ :=
    ⟨hC, fun _ h => polyHardy_comp_le_of_analytic hp hd.continuousOn hΦ hC hpoly h⟩
  exact iInf_le (fun k : analyticCompBounds p Φ => k.val) ⟨C,hb⟩

end
end PolydiscLean
