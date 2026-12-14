import PolydiscLean.TheoremSchComp
import PolydiscLean.TheoremTwoAnalytic
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean

theorem theorem_two {p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r) :
    ∃ K L U V C D : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ U ≠ ∞ ∧ V ≠ ∞ ∧ C ≠ ∞ ∧ D ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin 2 → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc 2) →
    ∀ {W : Torus m → Fin 2 → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    let A := ⨆ R, dyadicRatio μ R
    let E := analyticHardyEssentialPower p Φ
    let S := ∑' R, dyadicRatio μ R ^ (r/2)
    ((analyticCompBounds p Φ).Nonempty ↔ A ≠ ∞) ∧
    analyticCompPower p Φ ≤ K * A ∧ A ≤ L * analyticCompPower p Φ ∧
    (AnalyticHardyCompact m 2 p Φ ↔ Tendsto (dyadicRatio μ) cofinite (𝓝 0)) ∧
    ((analyticCompBounds p Φ).Nonempty →
      E ≤ U * dyadicC0Distance μ ∧ dyadicC0Distance μ ≤ V * E ∧
      Tendsto (dyadicAreaPower μ) (𝓝[>] 0) (𝓝 (dyadicC0Distance μ))) ∧
    ((∃ T, SchCompExtends W T ∧ SchClass T r) ↔ S ≠ ∞) ∧
    ∀ {T}, SchCompExtends W T → SchClass T r →
      ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy 2)}, SchSingularBasis T b →
      schSpectralPower T b r ≤ C * S ∧ S ≤ D * schSpectralPower T b r := by
  obtain ⟨K,L,U,V,hK,hL,hU,hV,H⟩ := theorem_two_bounded_compact hp
  obtain ⟨C,D,hC,hD,G⟩ := theorem_sch_comp 2 hr
  refine ⟨K,L,U,V,C,D,hK,hL,hU,hV,hC,hD,?_⟩
  intro m Φ hd hΦ W σ hσ ht μ A E S
  obtain ⟨ha,hb,hc,he,hf⟩ := H hd hΦ hσ ht
  obtain ⟨hg,hh⟩ := G hd hΦ ht
  have hs : S = schWindowSum μ (r/2) := (schWindowSum_bidisc μ _).symm
  rw [hs]
  refine ⟨ha,hb,hc,he,hf,hg,?_⟩
  intro T hT hclass ι b hsing
  obtain ⟨_,h₁,h₂,h₃⟩ := hh hT hclass hsing
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left h₂ bot_le),h₃⟩

end PolydiscLean
