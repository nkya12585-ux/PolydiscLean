import PolydiscLean.PackBlock
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packTilt (q : ℝ) (R : SchIndex d) := schFactor (schLevel R) ^ (q⁻¹/2)
def packBound (d : ℕ) (q : ℝ) := (338:ℝ≥0∞)^d * schGapBound d (q⁻¹/2)

theorem packBound_finite (d : ℕ) {q : ℝ} (hq : 0 < q) : packBound d q ≠ ∞ :=
  ENNReal.mul_ne_top (by finiteness) (schGapBound_finite d (by positivity))

theorem packRow (R : SchIndex d) (w : SchIndex d → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    ∑' S, packEntry R S * w S * packTilt q S ≤
      packBound d q * (∑' S, w S ^ q)^q⁻¹ * packTilt q R := by
  have hq' := zero_lt_one.trans_le hq
  let n := schLevel R
  let A := (338:ℝ≥0∞)^d * (∑' S, w S ^ q)^q⁻¹ * packTilt q R
  have h (k : Fin d → ℕ) :
      ∑ u : SchOffset k, packEntry R (schAt k u) * w (schAt k u) * packTilt q (schAt k u)
        ≤ A * schGap n k ^ (q⁻¹/2) := by
    have ht (u : SchOffset k) : packTilt q (schAt k u) = schFactor k ^ (q⁻¹/2) := rfl
    simp_rw [ht,← sum_mul]
    refine (mul_le_mul' (packBlock R k w hq) le_rfl).trans_eq ?_
    unfold A packTilt n
    rw [mul_assoc _ (schFactor _ ^ _) (schGap _ _ ^ _),← packTilt_identity _ _ hq']
    ac_rfl
  rw [schIndex_sum]
  refine (ENNReal.tsum_le_tsum h).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (schGap_sum n (by positivity : 0 < q⁻¹/2))).trans_eq ?_
  unfold A packBound
  ac_rfl

end
end PolydiscLean
