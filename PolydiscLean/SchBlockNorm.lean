import PolydiscLean.SchTrace
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

def schSamplingBound (d : ℕ) := ((338:ℝ≥0∞)^d)^2

theorem schEnergy_norm (x : schHardy d) (n k : Fin d → ℕ) :
    ∑ u : SchOffset n, schEnergy μ (schAt n u) k x ≤
      schSamplingBound d * schChunkMass k x := by
  let s := schOffsetFinset k
  let c := fun a => x (schBin k + a)
  let f := fun u : SchOffset n => schVolume (schAt n u) * schSample (schAt n u) s c
  have hn (u : SchOffset n) : 0 ≤ schSample (schAt n u) s c :=
    integral_nonneg fun y => mul_nonneg (schPoisson_positive (schCenter_mem _) y).le (sq_nonneg _)
  have hf (u) : 0 ≤ f u := mul_nonneg (schVolume_pos _).le (hn u)
  have he (u : SchOffset n) :
      schEnergy μ (schAt n u) k x ≤
        (338:ℝ≥0∞)^d * ENNReal.ofReal (f u) := by
    have hh (z) (hz : z ∈ schCell (schAt n u)) :
        ‖schChunk k x z‖ₑ ^ 2 ≤ ENNReal.ofReal (338^d * schSample (schAt n u) s c) := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),schChunk_factor,norm_mul,mul_pow]
      refine ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (sq_nonneg _) ?_).trans
        (schSample_bound hz s c))
      exact pow_le_one₀ (norm_nonneg _) (schMonomial_le (schCell_open hz) _)
    refine (schNormed_avg _ _ hh).trans_eq ?_
    unfold f
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 338^d),
      ENNReal.ofReal_mul (schVolume_pos _).le,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    ac_rfl
  refine (sum_le_sum (fun u _ => he u)).trans ?_
  rw [← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun u _ => hf u)]
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (schSample_sum n s c))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← mul_assoc,← sq]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,schSamplingBound,schChunkMass,s,c]

end
end PolydiscLean
