import PolydiscLean.SchTilt
import PolydiscLean.SchBlockNorm
open MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
abbrev SchPair (d : ℕ) := SchIndex d × (Fin d → ℕ)
def schLevel (R : SchIndex d) (j : Fin d) := (R j).1
def schRow (μ : Measure (Fin d → ℂ)) (p : ℝ) (x : schHardy d) (a : SchPair d) :=
  schTilt p (schLevel a.1) a.2 * schEnergy μ a.1 a.2 x
def schWeightedRatio (μ : Measure (Fin d → ℂ)) (p : ℝ) (a : SchPair d) :=
  (schTilt p (schLevel a.1) a.2)⁻¹ ^ 2 * schCellRatio μ a.1

theorem schRow_sum {p : ℝ} (hp : 0 < p) (x : schHardy d) :
    ∑' a, schRow μ p x a ≤ schGapBound d p * schSamplingBound d * ‖x‖ₑ^2 := by
  rw [ENNReal.tsum_prod',ENNReal.tsum_comm,← schChunkMass_sum,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [schIndex_sum,mul_assoc]
  have hh := mul_le_mul' (schGap_sum k hp) (le_refl (schSamplingBound d * schChunkMass k x))
  refine le_trans ?_ hh
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  change ∑ u : SchOffset n, schTilt p n k * schEnergy μ (schAt n u) k x ≤ _
  rw [← mul_sum,schTilt,schGap_symm n k]
  exact mul_le_mul' le_rfl (schEnergy_norm x n k)

theorem schRow_cell {p : ℝ} (hp : 0 < p) (x : schHardy d) (R : SchIndex d) :
    (∫⁻ z in schCell R, ‖⟪schKernel z,x⟫_ℂ‖ₑ^2 ∂μ) ≤
      schGapBound d p * ∑' k, schRow μ p x (R,k) * schWeightedRatio μ p (R,k) := by
  let F := fun k z => (schTilt p (schLevel R) k)⁻¹ * ‖schChunk k x z‖ₑ^2
  have hm (k) : Measurable (F k) :=
    measurable_const.mul ((schChunk_continuous k x).measurable.eNorm.pow_const _)
  have hh : (∫⁻ z in schCell R, ‖⟪schKernel z,x⟫_ℂ‖ₑ^2 ∂μ) ≤
      ∫⁻ z in schCell R, schGapBound d p * ∑' k, F k z ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with z hz
    rw [← (schChunk_sum x (schCell_open hz)).tsum_eq]
    exact (pow_le_pow_left' eNorm_tsum_le_tsum_eNorm 2).trans
      (schTilt_cauchy hp (schLevel R) (fun k => ‖schChunk k x z‖ₑ))
  rw [lintegral_const_mul' _ _ (schGapBound_finite _ hp),
    lintegral_tsum (fun k => (hm k).aemeasurable)] at hh
  refine hh.trans_eq (congrArg (schGapBound d p * ·) (tsum_congr fun k => ?_))
  unfold F schRow schWeightedRatio
  rw [schTilt_cancel hp,schEnergy_eq,lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (schTilt_pos _ _ _).ne')]

theorem schRow_global {p : ℝ} (hp : 0 < p) (ho : ∀ᵐ w ∂μ, w ∈ polydisc d) (x : schHardy d) :
    (∫⁻ z, ‖⟪schKernel z,x⟫_ℂ‖ₑ^2 ∂μ) ≤
      schGapBound d p * ∑' a, schRow μ p x a * schWeightedRatio μ p a := by
  rw [schCell_integral μ ho,ENNReal.tsum_prod',← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun R => schRow_cell hp x R

end
end PolydiscLean
