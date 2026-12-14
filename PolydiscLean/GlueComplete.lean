import PolydiscLean.GlueTrace
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section
namespace GlueRun
variable (G : GlueRun)

theorem coord_fin (j n) : polyHardy 1 (G.coord j n) ≠ ∞ := by
  have h := G.coord_diff j n
  rw [hardy_closed_boundary h.differentiableOn h.continuous.continuousOn (by norm_num)]
  simp only [ENNReal.rpow_one]
  exact ne_top_of_le_ne_top (b := ∫⁻ _ : Torus 2, (1 : ℝ≥0∞) ∂torusMeasure 2)
    (by simp) (lintegral_mono fun x => G.coord_ray j n x)

theorem coord_cauchy (j a b) :
    polyHardy 1 (fun z => G.coord j a z - G.coord j b z) ≤ G.error j a + G.error j b := by
  have h : Differentiable ℂ (fun z => G.coord j a z - G.coord j b z) := (G.coord_diff j a).sub (G.coord_diff j b)
  rw [hardy_closed_boundary h.differentiableOn h.continuous.continuousOn (by norm_num)]
  simp only [ENNReal.rpow_one]
  have hm : Measurable (fun x : Torus 2 => ‖G.coord j a (ray x 1) - G.trace x j‖ₑ) := by
    simp_rw [gluePoint_ray]
    exact (((G.coord_diff j a).continuous.measurable.comp (pairPoint_cont.measurable.comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))).sub
      ((measurable_pi_apply j).comp G.trace_meas)).enorm
  unfold error
  rw [← lintegral_add_left hm]
  exact lintegral_mono fun x => glue_enorm_sub _ _ _

theorem coord_complete (j : Fin 2) :
    ∃ g : DiscPoint → ℂ, DifferentiableOn ℂ g (polydisc 2) ∧
      Tendsto (fun n => polyHardy 1 (fun z => G.coord j n z - g z)) atTop (𝓝 0) ∧
      ∀ w ∈ polydisc 2, Tendsto (fun n => G.coord j n w) atTop (𝓝 (g w)) := by
  have hc (ε : ℝ≥0∞) (he : 0 < ε) : ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      polyHardy 1 (fun z => G.coord j a z - G.coord j b z) ≤ ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((G.error_zero j).eventually
      (Iio_mem_nhds (show 0 < ε/2 from ENNReal.div_pos he.ne' (by norm_num))))
    refine ⟨N,fun a b ha hb => (G.coord_cauchy j a b).trans ?_⟩
    exact (add_le_add (le_of_lt (hN a ha)) (le_of_lt (hN b hb))).trans_eq (ENNReal.add_halves ε)
  obtain ⟨g,hg,_,ht⟩ := polyHardy_complete (by norm_num : (0:ℝ)<1) (G.coord j)
    (fun n => (G.coord_diff j n).differentiableOn) (G.coord_fin j) hc
  refine ⟨g,hg,ht,fun w hw => ?_⟩
  have hh := polyHardy_tendsto_zero_pointwise (by norm_num : (0:ℝ)<1)
    (F := fun n z => G.coord j n z - g z)
    (fun n => (G.coord_diff j n).differentiableOn.sub hg) ht hw
  simpa using hh.add_const (g w)

end GlueRun
end
end PolydiscLean

