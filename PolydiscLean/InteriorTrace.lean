import PolydiscLean.PoissonUnbounded
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

structure InteriorTrace (Φ : DiscPoint → DiscPoint) (W : Torus 2 → DiscPoint) : Prop where
  diff : DifferentiableOn ℂ Φ (polydisc 2)
  maps : MapsTo Φ (polydisc 2) (polydisc 2)
  meas : Measurable W
  inside : ∀ x, W x ∈ polydisc 2
  limit : ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧ ∀ᵐ x ∂torusMeasure 2,
    Tendsto (fun n => Φ (ray x (radii (σ n)).val)) atTop (𝓝 (W x))

namespace InteriorTrace
variable {Φ : DiscPoint → DiscPoint} {W : Torus 2 → DiscPoint}
    (H : InteriorTrace Φ W)
include H

theorem support : ∀ᵐ w ∂(torusMeasure 2).map W, w ∈ polydisc 2 :=
  (ae_map_iff H.meas.aemeasurable (isOpen_polydisc 2).measurableSet).mpr
    (Eventually.of_forall H.inside)

theorem aeMeas {f : DiscPoint → ℂ} (hf : ContinuousOn f (polydisc 2)) :
    AEStronglyMeasurable f ((torusMeasure 2).map W) := by
  have hm := hf.aestronglyMeasurable (μ := (torusMeasure 2).map W)
    (isOpen_polydisc 2).measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem H.support] at hm

theorem fatou {f : DiscPoint → ℂ} (hf : ContinuousOn f (polydisc 2)) :
    (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂(torusMeasure 2).map W) ≤ polyHardy 2 (f ∘ Φ) := by
  obtain ⟨σ,_,ht⟩ := H.limit
  let F := fun n (x : Torus 2) => ‖f (Φ (ray x (radii (σ n)).val))‖ₑ ^ (2:ℝ)
  have hm (n) : Measurable (F n) :=
    (((hf.comp H.diff.continuousOn H.maps).comp_continuous (continuous_ray_radius _)
      (fun x => ray_radius_mem x _)).measurable.eNorm).pow_const _
  rw [lintegral_map' ((H.aeMeas hf).aemeasurable.enorm.pow_const _) H.meas.aemeasurable]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) ((lintegral_liminf_le (u := atTop) hm).trans ?_)
  · filter_upwards [ht] with x hx
    have hh := (hf.continuousAt ((isOpen_polydisc 2).mem_nhds (H.inside x))).tendsto.comp hx
    exact ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto _ |>.comp hh.eNorm).liminf_eq.symm
  · refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (le_iSup (fun r : Radius =>
      ∫⁻ x, ‖(f ∘ Φ) (ray x r.val)‖ₑ ^ (2:ℝ) ∂torusMeasure 2) (radii (σ n)))

theorem memLp (hc : AnalyticHardyCompact 2 2 2 Φ)
    {f : DiscPoint → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc 2)) (hu : polyHardy 2 f ≤ 1) :
    MemLp f 2 ((torusMeasure 2).map W) := by
  obtain ⟨_,g,_,hg,hg',hh⟩ := hc (fun _ => f) (fun _ => hf) (fun _ => hu)
  obtain ⟨_,hn⟩ := (hh.eventually (Iio_mem_nhds (by norm_num : (0:ℝ≥0∞) < 1))).exists
  have hne : polyHardy 2 (fun z => f (Φ z) - g z) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_lt hn)
  have hb := polyHardy_add_le_two_rpow (by norm_num : (0:ℝ)<2) (g := g)
    (f := fun z => f (Φ z) - g z) ((hf.continuousOn.comp H.diff.continuousOn H.maps).sub hg.continuousOn)
  simp only [sub_add_cancel] at hb
  have hfin : (∫⁻ w, ‖f w‖ₑ ^ (2:ℝ) ∂(torusMeasure 2).map W) ≠ ∞ :=
    ne_top_of_le_ne_top (by finiteness) ((H.fatou hf.continuousOn).trans hb)
  have hm := H.aeMeas hf.continuousOn
  rw [memLp_iff]
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm,eLpNorm'_eq_lintegral_eNorm,
    ENNReal.toReal_ofNat]
  exact (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin).lt_top

end InteriorTrace
end
end PolydiscLean

