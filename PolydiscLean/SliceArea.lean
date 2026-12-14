import PolydiscLean.Rotation
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ}
def slicedArea (p c : ℝ) (G : (Fin m → ℂ) → ℂ) :=
  ∫⁻ u, areaPower p (cone c) (deriv (slice G u)) ∂torusMeasure m
def slicedHardy (p : ℝ) (G : (Fin m → ℂ) → ℂ) :=
  ∫⁻ u, hardyPower p (slice G u) ∂torusMeasure m

theorem slice_at_zero (G : (Fin m → ℂ) → ℂ) (u : Torus m) : slice G u 0 = G 0 := by
  have e : ray u 0 = 0 := by ext j; simp [ray]
  simp [slice,e]

theorem slice_area {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (m : ℕ) (G : (Fin m → ℂ) → ℂ),
      DifferentiableOn ℂ G (polydisc m) →
      polyHardy p G ≤ slicedHardy p G ∧
      slicedHardy p G ≤ C * (‖G 0‖ₑ ^ p + slicedArea p c G) ∧
      ‖G 0‖ₑ ^ p + slicedArea p c G ≤ C * slicedHardy p G := by
  obtain ⟨C,hC,h⟩ := disc_area hp hc
  refine ⟨C,hC,?_⟩
  intro n G hg
  refine ⟨poly_le_slice p hg,?_⟩
  have a := fun u => h (slice G u) (slice_diff hg u)
  simp only [slice_at_zero] at a
  have e : ‖G 0‖ₑ ^ p + slicedArea p c G =
      ∫⁻ u, ‖G 0‖ₑ ^ p + areaPower p (cone c) (deriv (slice G u)) ∂torusMeasure n := by
    rw [lintegral_add_left measurable_const]
    simp [slicedArea]
  rw [e]
  unfold slicedHardy
  rw [← lintegral_const_mul' _ _ hC,← lintegral_const_mul' _ _ hC]
  exact ⟨lintegral_mono (fun u => (a u).1),lintegral_mono (fun u => (a u).2)⟩
end
end PolydiscLean
