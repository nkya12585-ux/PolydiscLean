import PolydiscLean.TheoremOpen
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem cor_measure : ∃ μ : Measure DiscPoint, IsProbabilityMeasure μ ∧
    (∀ᵐ w ∂μ, w ∈ polydisc 2) ∧ AnalyticEmbeddingCompact μ ∧
    ∀ ε : ℝ, 0 < ε → connectedRatioPower μ ε = ∞ := by
  obtain ⟨Φ,W,H⟩ := theorem_open
  obtain ⟨σ,_,ht⟩ := H.limit
  have hp := (trace_distribution H.diff.continuousOn (fun _ hw j => (H.maps hw j).le) ht).2.1
  exact ⟨_,hp,H.toInteriorTrace.support,H.inclusion,H.connected⟩

theorem OpenExample.dyadic {Φ W} (H : OpenExample Φ W) :
    Tendsto (dyadicRatio ((torusMeasure 2).map W)) cofinite (𝓝 0) := by
  obtain ⟨σ,hσ,ht⟩ := H.limit
  obtain ⟨_,_,_,_,hh⟩ := dyadic_operator_bounds (le_refl (2:ℝ))
  exact (hh H.diff H.maps hσ ht).2.2.2.mp (H.compact 2 le_rfl)

theorem OpenExample.bounds {Φ W} (H : OpenExample Φ W) {p : ℝ} (hp : 2 ≤ p) :
    (analyticCompBounds p Φ).Nonempty := by
  obtain ⟨σ,hσ,ht⟩ := H.limit
  obtain ⟨_,_,_,_,hh⟩ := dyadic_operator_bounds hp
  apply (hh H.diff H.maps hσ ht).2.2.1.mpr
  let μ := (torusMeasure 2).map W
  letI : IsProbabilityMeasure μ :=
    (trace_distribution H.diff.continuousOn (fun _ hw j => (H.maps hw j).le) ht).2.1
  have he : ∀ᶠ R in cofinite, dyadicRatio μ R < 1 :=
    H.dyadic.eventually (Iio_mem_nhds (by norm_num))
  let s := {R | ¬ dyadicRatio μ R < 1}
  have hs : s.Finite := he
  have hf (R) : dyadicRatio μ R ≠ ∞ := by
    unfold dyadicRatio
    exact ENNReal.div_ne_top (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr (dyadicArea_pos _)).ne'
  refine ne_top_of_le_ne_top (b := 1 + ∑ R ∈ hs.toFinset, dyadicRatio μ R)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.sum_ne_top.mpr fun R _ => hf R⟩)
    (iSup_le fun R => ?_)
  by_cases h : dyadicRatio μ R < 1
  · exact h.le.trans (le_add_of_nonneg_right bot_le)
  · exact (Finset.single_le_sum (f := dyadicRatio μ) (fun _ _ => bot_le)
      (hs.mem_toFinset.mpr h)).trans (le_add_of_nonneg_left bot_le)

theorem OpenExample.kernel_bounded {Φ W} (H : OpenExample Φ W) :
    kernelSup ((torusMeasure 2).map W) 1 ≠ ∞ := by
  obtain ⟨σ,hσ,ht⟩ := H.limit
  obtain ⟨_,_,_,_,_,_,_,_,hh⟩ := cor_kernel (le_refl (2:ℝ))
  exact (hh H.diff H.maps hσ ht).2.2.1.mp (H.bounds le_rfl)

end
end PolydiscLean
