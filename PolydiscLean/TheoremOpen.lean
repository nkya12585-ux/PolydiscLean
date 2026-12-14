import PolydiscLean.RectangleArea
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

structure OpenExample (Φ : DiscPoint → DiscPoint) (W : Torus 2 → DiscPoint)
    : Prop extends InteriorTrace Φ W where
  zero : Φ 0 = 0
  derivative : HasFDerivAt Φ ((1/16:ℂ) • ContinuousLinearMap.id ℂ DiscPoint) 0
  compact : ∀ p : ℝ, 2 ≤ p → AnalyticHardyCompact 2 2 p Φ
  inclusion : AnalyticEmbeddingCompact ((torusMeasure 2).map W)
  rect : Tendsto (rectangleAreaPower ((torusMeasure 2).map W)) (𝓝[>] 0) (𝓝 0)
  connected : ∀ ε : ℝ, 0 < ε → connectedRatioPower ((torusMeasure 2).map W) ε = ∞
  strict : StrictBlowup ((torusMeasure 2).map W)
  poisson : PoissonUnbounded ((torusMeasure 2).map W)
  kernel : Tendsto (fun b : polydisc 2 => kernelTest ((torusMeasure 2).map W) b.val)
    (comap (fun b : polydisc 2 => ‖b.val‖) (𝓝[<] 1)) (𝓝 0)
  weak : ∀ r : ℝ, 0 < r → ¬ ∃ U, SchCompExtends W U ∧ SchWeakClass U r

set_option maxHeartbeats 850000 in
theorem theorem_open : ∃ Φ W, OpenExample Φ W := by
  obtain ⟨G⟩ := glueRun_exists
  obtain ⟨Φ,σ,hd,hm,hz,hder,hσ,ht⟩ := G.realize
  have H : InteriorTrace Φ G.trace := ⟨hd,hm,G.trace_meas,fun x =>
    (pi_norm_lt_iff zero_lt_one).mp (G.inside (x 0,x 1)),σ,hσ,ht⟩
  have hc : AnalyticHardyCompact 2 2 2 Φ := by
    apply (analytic_compact_collar_iff (d := 1) (by norm_num : (0:ℝ)<2) hd hm hσ ht).mpr
    rw [G.trace_map]
    exact G.collar_zero
  have ha (p : ℝ) (hp : 2 ≤ p) : AnalyticHardyCompact 2 2 p Φ ↔
      Tendsto (dyadicRatio ((torusMeasure 2).map G.trace)) cofinite (𝓝 0) := by
    obtain ⟨_,_,_,_,hh⟩ := dyadic_operator_bounds hp
    exact (hh hd hm hσ ht).2.2.2
  have hu := (ha 2 le_rfl).mp hc
  have hb : StrictBlowup ((torusMeasure 2).map G.trace) := by rw [G.trace_map]; exact G.blowup
  letI : IsProbabilityMeasure ((torusMeasure 2).map G.trace) := by rw [G.trace_map]; infer_instance
  refine ⟨Φ,G.trace,⟨H,hz,hder,fun p hp => (ha p hp).mpr hu,H.compact hc,
    rectangleArea_zero ((dyadicTail_zero_iff _).mpr hu),fun _ he => hb.connected he,
    hb,hb.poisson H.support,?_,?_⟩⟩
  · obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := cor_kernel (le_refl (2:ℝ))
    exact (hh hd hm hσ ht).2.2.2.1.mp hc
  · intro r hr hs
    have hw := (schWeakComp_iff hd hm ht hr).mp hs
    have ht' : ∀ᵐ w ∂(torusMeasure 2).map G.trace, w ∈ closedPolydisc 2 :=
      H.support.mono fun w hw j => (hw j).le
    obtain ⟨T,he,hT⟩ := (cor_weak ht' hr).mpr hw
    exact hb.not_vanishing (cor_weak_vanish hr he hT)

end
end PolydiscLean
