import PolydiscLean.SchWeak
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def schWeakPower (T : E →L[ℂ] F) {ι : Type} (b : HilbertBasis ι ℂ E) (r : ℝ) :=
  schWeak (fun i => ‖T (b i)‖ₑ ^ 2) (r/2)

def SchWeakClass (T : E →L[ℂ] F) (r : ℝ) :=
  IsCompactOperator T ∧ ∃ (ι : Type) (b : HilbertBasis ι ℂ E),
    SchSingularBasis T b ∧ schWeakPower T b r ≠ ∞

variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schWeakNecessary {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d}
    {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (he : schExtends hc T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {r : ℝ} (hr : 0 < r) (hs : schWeakPower T b r ≠ ∞) :
    schWeak (schCellRatio μ) (r/2) ≤ schLowerBound d (r/2) * schWeakPower T b r := by
  classical
  have hq : 0 < r/2 := by positivity
  refine schWeak_le hq ?_
  intro t ht' _ S hS
  have hf := schWeak_finite hq hs (ENNReal.mul_pos (schCut_pos d).ne' ht'.ne')
  let s := hf.toFinset
  have hmem (i) : i ∈ s ↔ schCut d * t < ‖T (b i)‖ₑ^2 := Set.Finite.mem_toFinset _
  have h := schCount he ht hb (s := s) (fun i hi => le_of_not_gt (mt (hmem i).mpr hi)) hS
  have hu : (schCut d*t)^(r/2) * s.card ≤ schWeakPower T b r :=
    schWeak_bound _ (fun i hi => (hmem i).mp hi)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hu
  refine (mul_le_mul' le_rfl h).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl hu)
  rw [schLowerBound]
  have ha : ((schCut d)^(r/2))⁻¹ * (schCut d)^(r/2) = 1 := ENNReal.inv_mul_cancel (ENNReal.rpow_pos (schCut_pos d) (schCut_finite d)).ne'
    (ENNReal.rpow_ne_top_of_nonneg hq.le (schCut_finite d))
  calc
    _ = 1 * (t ^ (r/2) * (schCountBound d * s.card)) := (one_mul _).symm
    _ ≤ _ := by rw [← ha]; exact le_of_eq (by ac_rfl)

end
end PolydiscLean

