import PolydiscLean.SchCompactBoundary
import PolydiscLean.SchParseval
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def schHardyBasis (d : ℕ) : HilbertBasis (Fin d → ℕ) ℂ (schHardy d) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

theorem schHardyBasis_eq (a : Fin d → ℕ) : schHardyBasis d a = schBasis a := by
  exact (schHardyBasis d).repr_self a

theorem schHS_spectral {ι : Type} (T : schHardy d →L[ℂ] E)
    (b : HilbertBasis ι ℂ (schHardy d)) : schSpectralPower T b 2 = schHS T := by
  rw [schSquare_eq T b (schHardyBasis d)]
  simp only [schSpectralPower,schHardyBasis_eq,ENNReal.rpow_two,schHS]

theorem schClass_two (T : schHardy d →L[ℂ] E) :
    SchClass T 2 ↔ IsCompactOperator T ∧ schHS T ≠ ∞ := by
  constructor
  · rintro ⟨hc,ι,b,_,h⟩
    exact ⟨hc,by rwa [schHS_spectral] at h⟩
  · rintro ⟨hc,hs⟩
    obtain ⟨ι,b,hb⟩ := schSingularBasis_exists T hc
    exact ⟨hc,ι,b,hb,by rwa [schHS_spectral]⟩

variable {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem sch_two (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) :
    (∃ T : schHardy d →L[ℂ] Lp ℂ 2 μ, schExtends hμ T ∧ SchClass T 2) ↔
      schWindowSum μ 1 ≠ ∞ := by
  simp_rw [schClass_two]
  exact schHS_exists hμ

theorem sch_two_estimates {hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d}
    {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (he : schExtends hμ T) (ht : IsCompactOperator T)
    {ι : Type} (b : HilbertBasis ι ℂ (schHardy d)) :
    (2:ℝ≥0∞)⁻¹ ^ d * schCellSum μ 1 ≤ schSpectralPower T b 2 ∧
    schSpectralPower T b 2 ≤ (2:ℝ≥0∞)^d * schCellSum μ 1 := by
  rw [schHS_spectral,schHS_eq he]
  exact schHilbert_interior μ (schCompact_support he ht)

end
end PolydiscLean
