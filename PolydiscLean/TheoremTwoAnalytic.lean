import PolydiscLean.CorFaces
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean

theorem theorem_two_bounded_compact {p : ℝ} (hp : 2 ≤ p) :
    ∃ K L U V : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ U ≠ ∞ ∧ V ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin 2 → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc 2) →
    ∀ {W : Torus m → Fin 2 → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    let A := ⨆ R, dyadicRatio μ R
    let E := analyticHardyEssentialPower p Φ
    ((analyticCompBounds p Φ).Nonempty ↔ A ≠ ∞) ∧
    analyticCompPower p Φ ≤ K * A ∧ A ≤ L * analyticCompPower p Φ ∧
    (AnalyticHardyCompact m 2 p Φ ↔ Tendsto (dyadicRatio μ) cofinite (𝓝 0)) ∧
    ((analyticCompBounds p Φ).Nonempty →
      E ≤ U * dyadicC0Distance μ ∧ dyadicC0Distance μ ≤ V * E ∧
      Tendsto (dyadicAreaPower μ) (𝓝[>] 0) (𝓝 (dyadicC0Distance μ))) := by
  obtain ⟨K,L,hK,hL,H⟩ := dyadic_operator_bounds hp
  obtain ⟨U,V,hU,hV,G⟩ := eq_essential hp
  refine ⟨K,L,U,V,hK,hL,hU,hV,?_⟩
  intro m Φ hd hΦ W σ hσ ht μ A E
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H hd hΦ hσ ht
  exact ⟨h₃,h₁,h₂,h₄,G hd hΦ hσ ht⟩

end PolydiscLean
