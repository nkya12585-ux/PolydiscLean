import PolydiscLean.SchWeakIso
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem cor_weak_comp (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin d → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc d) →
    ∀ {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ},
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    ((∃ U, SchCompExtends W U ∧ SchWeakClass U r) ↔ schWeak (schRatio μ) (r/2) ≠ ∞) ∧
    ∀ {U}, SchCompExtends W U → SchWeakClass U r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)}, SchSingularBasis U b →
      (∀ᵐ w ∂μ, w ∈ polydisc d) ∧
      schWeakPower U b r ≤ C * schWeak (schCellRatio μ) (r/2) ∧
      schWeak (schCellRatio μ) (r/2) ≤ schWeak (schRatio μ) (r/2) ∧
      schWeak (schRatio μ) (r/2) ≤ D * schWeakPower U b r := by
  obtain ⟨C,D,hC,hD,h⟩ := cor_weak_estimate (d := d) hr
  refine ⟨C,D,hC,hD,?_⟩
  intro m Φ hd hΦ W σ ht μ
  refine ⟨schWeakComp_iff hd hΦ ht hr,?_⟩
  intro U hu hc ι b hb
  obtain ⟨hw,hp,hs⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  obtain ⟨T,he,hT⟩ := (cor_weak hs hr).mpr ((schWeakComp_iff hd hΦ ht hr).mp ⟨U,hu,hc⟩)
  obtain ⟨I,hi⟩ := schPullback_isometry hw hs
  let J := (schHardyBoundary m).subtypeₗᵢ
  have heq : J.toContinuousLinearMap.comp U = I.toContinuousLinearMap.comp T := by
    apply schBasis_ext
    intro a
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he a]
    apply Lp.ext
    filter_upwards [hu a,hi a] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨h1,h2⟩ := schWeakIsometry J U b r
  rw [heq] at h1 h2
  obtain ⟨h3,h4⟩ := schWeakIsometry I T b r
  rw [← h2,h4]
  exact h he hT (h3.mp (h1.mpr hb))

end
end PolydiscLean
