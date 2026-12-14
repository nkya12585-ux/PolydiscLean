import PolydiscLean.TheoremAllCompactSufficiency

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

theorem oneCoordinate_polynomial_bounded_iff {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p
    (A 1 ≠ ∞ ↔ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ P : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) P) ≤
        C * polyHardy p (fun z => MvPolynomial.eval z P)) ∧
    (A 1 ≠ ∞ ↔ ∃ s : ℝ, 0 < s ∧ A s ≠ ∞) := by
  intro A
  obtain ⟨_, hμ, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  refine ⟨⟨fun h => boundedness_of_A1 hp hd hΦ hσ ht hμ h, ?_⟩, ?_⟩
  · rintro ⟨C, hC, H⟩
    obtain ⟨K, hK, hk⟩ := necessity_bounded_of_poly hp hd hΦ hσ ht hC H
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hC) hk
  · exact ⟨fun h => ⟨1, zero_lt_one, h⟩, A1_of_lim_finite d m hp hd hΦ hσ ht hμ⟩

theorem oneCoordinate_polynomial_compact_iff {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    PolyCompact m d p Φ ↔ Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0) :=
  ⟨necessity_compact_of_poly hp hd hΦ hσ ht, compactness_of_lim_zero hp hd hΦ hσ ht⟩

end PolydiscLean
