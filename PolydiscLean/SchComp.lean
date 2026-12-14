import PolydiscLean.SchHardyBoundary
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d m : ℕ} {W : Torus m → Fin d → ℂ} {Φ : (Fin m → ℂ) → Fin d → ℂ}

def SchCompExtends (W : Torus m → Fin d → ℂ) (U : schHardy d →L[ℂ] schHardyBoundary m) :=
  ∀ a, ∀ᵐ x ∂torusMeasure m, (U (schBasis a)).val x = schMonomial a (W x)

theorem schOutput_exists
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    ∃ v : (Fin d → ℕ) → schHardyBoundary m,
      ∀ a, ∀ᵐ x ∂torusMeasure m, (v a).val x = schMonomial a (W x) := by
  obtain ⟨hw,hp,hs⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  obtain ⟨I,hi⟩ := schPullback_isometry hw hs
  have hm (a) : I (schColumn hs a) ∈ schHardyBoundary m := by
    apply schBoundary_closed ((schMonomial_diff a).differentiableOn.comp hd hΦ)
      (fun _ hz => schMonomial_le (hΦ hz) a) (σ := σ)
    filter_upwards [ht,hi a] with x hx he
    rw [he]
    exact ((schMonomial_diff a).continuous.tendsto _).comp hx
  exact ⟨fun a => ⟨_,hm a⟩,hi⟩

theorem schComp_boundary
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) (r : ℝ) :
    (∃ U, SchCompExtends W U ∧ SchClass U r) ↔
      ∃ T, SchBoundaryExtension W T ∧ SchClass T r := by
  obtain ⟨v,hv⟩ := schOutput_exists hd hΦ ht
  let I := (schHardyBoundary m).subtypeₗᵢ
  have hi (T : schHardy d →L[ℂ] SchBoundaryL2 m) :
      SchBoundaryExtension W T ↔ ∀ a, T (schBasis a) = I (v a) := by
    refine ⟨fun h a => ?_,fun h a => ?_⟩
    · apply Lp.ext
      filter_upwards [h a,hv a] with x hx hy
      exact hx.trans hy.symm
    · rw [h a]
      exact hv a
  have ho (U : schHardy d →L[ℂ] schHardyBoundary m) :
      SchCompExtends W U ↔ ∀ a, U (schBasis a) = v a := by
    refine ⟨fun h a => ?_,fun h a => ?_⟩
    · apply Subtype.ext
      apply Lp.ext
      filter_upwards [h a,hv a] with x hx hy
      exact hx.trans hy.symm
    · rw [h a]
      exact hv a
  simp_rw [hi,ho]
  exact (schExtension_isometry I v r).symm

theorem schComp_iff
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {r : ℝ} (hr : 0 < r) :
    (∃ U, SchCompExtends W U ∧ SchClass U r) ↔
      schWindowSum ((torusMeasure m).map W) (r/2) ≠ ∞ := by
  obtain ⟨hw,hp,hs⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  exact (schComp_boundary hd hΦ ht r).trans ((schPullback_iff hw hs r).trans (theorem_sch hs hr))

end
end PolydiscLean
