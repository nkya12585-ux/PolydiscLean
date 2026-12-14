import PolydiscLean.GlueSymbol
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section
namespace GlueRun
variable (G : GlueRun)

theorem realize :
    ∃ (Φ : DiscPoint → DiscPoint) (σ : ℕ → ℕ), DifferentiableOn ℂ Φ (polydisc 2) ∧
      MapsTo Φ (polydisc 2) (polydisc 2) ∧ Φ 0 = 0 ∧
      HasFDerivAt Φ ((1/16:ℂ) • ContinuousLinearMap.id ℂ DiscPoint) 0 ∧
      Tendsto σ atTop atTop ∧ ∀ᵐ x ∂torusMeasure 2,
        Tendsto (fun n => Φ (ray x (radii (σ n)).val)) atTop (𝓝 (G.trace x)) := by
  obtain ⟨Φ,hd,hm,h0,hder,hlim⟩ := G.symbol
  obtain ⟨σ,V,hσ,hv⟩ := polydisc_radial_ae_subsequence hd hm
  have ha := (trace_distribution hd.continuousOn (fun _ hw j => (hm hw j).le) hv).1
  have hcoord (j : Fin 2) : (fun x => G.trace x j) =ᵐ[torusMeasure 2] (fun x => V x j) := by
    let f := fun n (x : Torus 2) => G.coord j n (ray x 1)
    have hc (n) : Continuous (f n) := by
      unfold f
      simp_rw [gluePoint_ray]
      exact (G.coord_diff j n).continuous.comp (pairPoint_cont.comp
        ((continuous_apply 0).prodMk (continuous_apply 1)))
    have ht : TendstoInMeasure (torusMeasure 2) f atTop (fun x => G.trace x j) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hc n).aestronglyMeasurable)
        (Eventually.of_forall (G.coord_limit j))
    have hΦ : DifferentiableOn ℂ (fun w => Φ w j) (polydisc 2) := differentiableOn_pi.mp hd j
    have he (n) : eLpNorm (f n - fun x => V x j) 1 (torusMeasure 2) =
        polyHardy 1 (fun z => G.coord j n z - Φ z j) := by
      have hmeas : AEMeasurable (fun x => V x j) (torusMeasure 2) := (measurable_pi_apply j).comp_aemeasurable ha
      rw [eLpNorm_one_eq_lintegral_eNorm
        ((hc n).aestronglyMeasurable.sub hmeas.aestronglyMeasurable)]
      have hd' : DifferentiableOn ℂ (fun z => G.coord j n z - Φ z j) (polydisc 2) :=
        (G.coord_diff j n).differentiableOn.sub hΦ
      have hb (w) (hw : w ∈ polydisc 2) : ‖G.coord j n w - Φ w j‖ ≤ 2 := by
        have hq : ‖G.coord j n w‖ ≤ 1 := (norm_le_pi_norm ((G.step n).p w) j).trans
          (pairPoint_open (G.step n).poly.diff (G.step n).range (fun k => (hw k).le)).le
        exact (norm_sub_le _ _).trans (by linarith [hm hw j])
      have hh : ∀ᵐ x ∂torusMeasure 2, Tendsto (fun k =>
          G.coord j n (ray x (radii (σ k)).val) - Φ (ray x (radii (σ k)).val) j)
          atTop (𝓝 (f n x - V x j)) := by
        filter_upwards [hv] with x hx
        have hq := (trace_of_closed_extension
          (G.step n).poly.diff.continuous.continuousOn x).comp hσ.tendsto_atTop
        exact (tendsto_pi_nhds.mp hq j).sub (tendsto_pi_nhds.mp hx j)
      rw [hardy_of_cofinal_trace hd' (by norm_num : (0:ℝ)<1) σ hσ.tendsto_atTop
        (fun x => f n x - V x j) hb hh]
      simp only [Pi.sub_apply,ENNReal.rpow_one]
    have ht' : TendstoInMeasure (torusMeasure 2) f atTop (fun x => V x j) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
      simp_rw [he]
      exact hlim j
    exact tendstoInMeasure_ae_unique ht ht'
  refine ⟨Φ,σ,hd,hm,h0,hder,hσ.tendsto_atTop,?_⟩
  filter_upwards [hv,ae_all_iff.mpr hcoord] with x hx he
  rwa [show G.trace x = V x from funext he]

end GlueRun
end
end PolydiscLean

