import PolydiscLean.RadialTrace

open MeasureTheory Set Filter
open scoped Topology

namespace PolydiscLean

theorem cofinal_boundary_trace_ae_unique {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W V : Torus m → Fin d → ℂ} {σ τ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) (hτ : Tendsto τ atTop atTop)
    (hW : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hV : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (τ n)).val)) atTop (𝓝 (V u))) :
    W =ᵐ[torusMeasure m] V := by
  have hc (j : Fin d) : DifferentiableOn ℂ (fun z => Φ z j) (polydisc m) :=
    ((differentiable_apply j : Differentiable ℂ (fun w : Fin d → ℂ => w j))).comp_differentiableOn hd
  have hcoord (j : Fin d) : (fun u => W u j) =ᵐ[torusMeasure m] fun u => V u j := by
    let A := fun n (u : Torus m) => Φ (ray u (radii n).val) j
    have hA (n : ℕ) : AEStronglyMeasurable (A n) (torusMeasure m) := by
      apply Continuous.aestronglyMeasurable
      apply (hc j).continuousOn.comp_continuous _ (fun u => ray_radius_mem u _)
      exact continuous_pi fun k => continuous_const.mul
        ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply k))
    obtain ⟨g, hg⟩ := radial_scalar_tendstoInMeasure (hc j) (fun z hz => (hΦ hz j).le)
    have hWj : TendstoInMeasure (torusMeasure m) (A ∘ σ) atTop (fun u => W u j) :=
      tendstoInMeasure_of_tendsto_ae (fun n => hA (σ n))
        (hW.mono fun u hu => (continuous_apply j).continuousAt.tendsto.comp hu)
    have hVj : TendstoInMeasure (torusMeasure m) (A ∘ τ) atTop (fun u => V u j) :=
      tendstoInMeasure_of_tendsto_ae (fun n => hA (τ n))
        (hV.mono fun u hu => (continuous_apply j).continuousAt.tendsto.comp hu)
    exact (tendstoInMeasure_ae_unique hWj (hg.comp hσ)).trans
      (tendstoInMeasure_ae_unique (hg.comp hτ) hVj)
  exact (ae_all_iff.mpr hcoord).mono (fun _ hu => funext hu)

theorem cofinal_boundary_measure_unique {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W V : Torus m → Fin d → ℂ} {σ τ : ℕ → ℕ}
    (hσ : Tendsto σ atTop atTop) (hτ : Tendsto τ atTop atTop)
    (hW : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hV : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (τ n)).val)) atTop (𝓝 (V u))) :
    (torusMeasure m).map W = (torusMeasure m).map V :=
  Measure.map_congr (cofinal_boundary_trace_ae_unique hd hΦ hσ hτ hW hV)

theorem cofinal_boundary_trace_agrees_with_radial {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W V : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hW : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hV : ∀ᵐ u ∂torusMeasure m, Tendsto (fun r : ℝ => Φ (ray u r)) (𝓝[<] 1) (𝓝 (V u))) :
    W =ᵐ[torusMeasure m] V := by
  have hr : Tendsto (fun n => (radii n).val) atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨radii_tendsto, Eventually.of_forall fun n => (radii n).property.2⟩
  exact cofinal_boundary_trace_ae_unique hd hΦ hσ tendsto_id hW (hV.mono fun _ hu => hu.comp hr)

end PolydiscLean
