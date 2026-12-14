import PolydiscLean.DiscMix
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 700000 in
theorem discMix_limit {R : ℝ} {a : DiscPoint} {p q : ℂ → DiscPoint}
    (hp : DiscTrial R a p) (hq : DiscTrial R a q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {F : DiscPoint → ℝ} (hf : Continuous F) :
    Tendsto (fun n => discDoubleMean F (discMix p q t n)) atTop
      (𝓝 (t * discMean F p + (1-t) * discMean F q)) := by
  let S := circleArc 0 t
  have hs : MeasurableSet S := by unfold S; rw [circleArc_ball _ ht.2]; exact measurableSet_ball
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : DiscPoint) R).exists_bound_of_continuousOn
    hf.continuousOn
  let d := fun n x => ∫ y, F (discMix p q t n (x,y)) ∂haar1
  let g := fun x => S.indicator (fun _ => discMean F p - discMean F q) x + discMean F q
  have hc (n) := hf.comp (discMix_cont hp.1 hq.1 t n)
  have hb (n x) : ‖d n x‖ ≤ C :=
    discMean_bound ((hc n).comp (continuous_const.prodMk continuous_id))
      fun y => hC _ (mem_closedBall_zero_iff.mpr (discMix_lt hp hq t n (x,y)).le)
  have hl (x) : Tendsto (fun n => d n x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [discMixWeight_event t ht.2 x] with n hn
    change discMixWeight t n x = S.indicator _ x at hn
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx] at hn
      simp [g,d,discMix,hn,indicator_of_mem hx,discMean]
    · rw [indicator_of_notMem hx] at hn
      simp [g,d,discMix,hn,indicator_of_notMem hx,discMean]
  have hi := tendsto_integral_of_dominated_convergence (μ := haar1) (F := d) (f := g)
    (fun _ => C) (fun n => (continuous_torus_mean (hc n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall hl)
  have he : (∫ x, g x ∂haar1) = t * discMean F p + (1-t) * discMean F q := by
    unfold g
    rw [integral_add ((integrable_const _).indicator hs) (integrable_const _),
      integral_indicator hs,setIntegral_const]
    simp [smul_eq_mul,measureReal_def,S,circleArc_mass _ ht.2,ENNReal.toReal_ofReal ht.1]
    ring
  rw [he] at hi
  exact hi

end
end PolydiscLean
