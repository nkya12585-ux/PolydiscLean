import PolydiscLean.SchWeighted
import PolydiscLean.SchSpectralDiagonal
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {ι κ E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}

theorem schPower_two_mul (z : ℝ≥0∞) (q : ℝ) :
    (z ^ 2) ^ q = z ^ (2*q) := by rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]

theorem schOverlap (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E) (f : ι → ℝ≥0∞) :
    ∑' j, ∑' i, ‖⟪b i,c j⟫_ℂ‖ₑ ^ 2 * f i = ∑' i, f i := by
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => ?_
  rw [ENNReal.tsum_mul_right,schParseval',← ofReal_norm,b.orthonormal.1 i,
    ENNReal.ofReal_one,one_pow,one_mul]

theorem SchSingularBasis.concave (hb : SchSingularBasis T b) (c : HilbertBasis κ ℂ E)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) :
    schSpectralPower T b (2*q) ≤ schSpectralPower T c (2*q) := by
  unfold schSpectralPower
  rw [← schOverlap b c]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have hw := schParseval b (c j)
  rw [show ‖c j‖ₑ = 1 by rw [← ofReal_norm,c.orthonormal.1 j,ENNReal.ofReal_one],one_pow] at hw
  have h := schConcave_tsum _ (fun i => ‖T (b i)‖ₑ ^ 2) hw hq hl
  rw [hb.diagonal] at h
  simpa only [schPower_two_mul] using h

theorem SchSingularBasis.convex (hb : SchSingularBasis T b) (c : HilbertBasis κ ℂ E)
    {q : ℝ} (hq : 1 ≤ q) :
    schSpectralPower T c (2*q) ≤ schSpectralPower T b (2*q) := by
  unfold schSpectralPower
  rw [← schOverlap b c]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have h := schWeighted_tsum (fun i => ‖⟪b i,c j⟫_ℂ‖ₑ ^ 2) (fun i => ‖T (b i)‖ₑ ^ 2) hq
  rw [hb.diagonal,schParseval,show ‖c j‖ₑ = 1 by
    rw [← ofReal_norm,c.orthonormal.1 j,ENNReal.ofReal_one],one_pow,ENNReal.one_rpow,one_mul] at h
  simpa only [schPower_two_mul] using h

end
end PolydiscLean
