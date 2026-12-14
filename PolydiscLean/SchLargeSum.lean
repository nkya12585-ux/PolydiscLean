import PolydiscLean.SchRow
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d  : ℕ} {ι : Type} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schRow_trace_one (b : HilbertBasis ι ℂ (schHardy d)) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (R : SchIndex d) (k : Fin d → ℕ) :
    ∑' i, schRow μ p (b i) (R,k) * schWeightedRatio μ p (R,k)^q ≤
      schGap (schLevel R) k ^ (1+p-2*p*q) *
        (((2:ℝ≥0∞)^d)^2 * schCellRatio μ R ^ q) := by
  let n := schLevel R
  let u : SchOffset n := fun j => (R j).2
  have ht : ∑' i, schEnergy μ R k (b i) ≤ ((2:ℝ≥0∞)^d)^2 * schGap n k :=
    schEnergy_trace b n u k
  simp only [schRow,schWeightedRatio,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  refine (mul_le_mul' (mul_le_mul' le_rfl ht) le_rfl).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,← schTilt_trace hp hq]
  unfold n
  ac_rfl

theorem schProduct_bound {α β γ : Type} (f : α → β × γ → ℝ≥0∞)
    (v : β → ℝ≥0∞) (g : β → γ → ℝ≥0∞) (C D : ℝ≥0∞)
    (hs : ∀ j, ∑' k, g j k ≤ C)
    (h : ∀ j k, ∑' i, f i (j,k) ≤ g j k * (D * v j)) :
    ∑' i, ∑' a, f i a ≤ C * D * ∑' j, v j := by
  rw [ENNReal.tsum_comm,ENNReal.tsum_prod',← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  refine (ENNReal.tsum_le_tsum (h j)).trans ?_
  rw [ENNReal.tsum_mul_right,mul_assoc]
  exact mul_le_mul' (hs j) le_rfl

theorem schRow_trace (b : HilbertBasis ι ℂ (schHardy d)) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hs : 0 < 1+p-2*p*q) :
    ∑' i, ∑' a, schRow μ p (b i) a * schWeightedRatio μ p a ^ q ≤
      schGapBound d (1+p-2*p*q) * ((2:ℝ≥0∞)^d)^2 * schCellSum μ q := by
  exact schProduct_bound (fun i a => schRow μ p (b i) a * schWeightedRatio μ p a ^ q)
    (fun R => schCellRatio μ R ^ q) (fun R k => schGap (schLevel R) k ^ (1+p-2*p*q))
    (schGapBound d (1+p-2*p*q)) (((2:ℝ≥0∞)^d)^2) (fun R => schGap_sum (schLevel R) hs) (schRow_trace_one (μ := μ) b hp hq)

def schIntegralPower (μ : Measure (Fin d → ℂ)) (x : schHardy d) :=
  ∫⁻ z, ‖⟪schKernel z,x⟫_ℂ‖ₑ^2 ∂μ

def schLargeBound (d : ℕ) (p q : ℝ) :=
  ((schGapBound d p)^q * (schGapBound d p * schSamplingBound d)^(q-1)) *
  (schGapBound d (1+p-2*p*q) * ((2:ℝ≥0∞)^d)^2)

theorem schLargeBound_finite (d : ℕ) {p q : ℝ} (hp : 0 < p)
    (hq : 1 ≤ q) (hs : 0 < 1+p-2*p*q) : schLargeBound d p q ≠ ∞ := by
  have ht := schGapBound_finite d hp
  have ht' := schGapBound_finite d hs
  unfold schLargeBound schSamplingBound
  have h0 := zero_le_one.trans hq
  have h1 := sub_nonneg.mpr hq
  finiteness

theorem schLarge_sum (ho : ∀ᵐ w ∂μ, w ∈ polydisc d) (b : HilbertBasis ι ℂ (schHardy d))
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hs : 0 < 1+p-2*p*q) :
    ∑' i, schIntegralPower μ (b i)^q ≤ schLargeBound d p q * schCellSum μ q := by
  have h0 := zero_lt_one.trans_le hq
  rw [schLargeBound,mul_assoc]
  refine le_trans ?_ (mul_le_mul' le_rfl (schRow_trace b hp h0 hs))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have h := schRow_sum (μ := μ) hp (b i)
  rw [b.orthonormal.eNorm_eq_one i,one_pow,mul_one] at h
  refine (ENNReal.rpow_le_rpow (schRow_global hp ho (b i)) h0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le,mul_assoc]
  exact mul_le_mul' le_rfl ((schWeighted_tsum _ _ hq).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow h (sub_nonneg.mpr hq)) le_rfl))

end
end PolydiscLean
