import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {ι : Type*}

theorem schWeighted (s : Finset ι) (w f : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, w i * f i)^p ≤ (∑ i ∈ s, w i)^(p-1) * ∑ i ∈ s, w i * f i ^ p := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
  let q := Real.conjExponent p
  have hc : p.HolderConjugate q := Real.HolderConjugate.conjExponent h
  have hq := hc.symm.pos
  have hp' := hc.pos
  have he (i : ι) : w i ^ q⁻¹ * (w i ^ p⁻¹ * f i) = w i * f i := by
    rw [← mul_assoc,← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      hc.symm.inv_add_inv_eq_one,ENNReal.rpow_one]
  have hh := ENNReal.inner_le_Lp_mul_Lq s (fun i => w i ^ q⁻¹)
    (fun i => w i ^ p⁻¹ * f i) hc.symm
  simp_rw [he,ENNReal.mul_rpow_of_nonneg _ _ hp'.le,← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp'.ne',inv_mul_cancel₀ hq.ne',ENNReal.rpow_one] at hh
  refine (ENNReal.rpow_le_rpow hh hp'.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
    one_div,one_div,inv_mul_cancel₀ hp'.ne',ENNReal.rpow_one,mul_comm q⁻¹,
    ← div_eq_mul_inv,hc.div_conj_eq_sub_one]

theorem schWeighted_tsum (w f : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' i, w i * f i)^p ≤ (∑' i, w i)^(p-1) * ∑' i, w i * f i ^ p := by
  rw [ENNReal.tsum_eq_iSup_sum,ENNReal.iSup_rpow_of_pos (zero_lt_one.trans_le hp)]
  refine iSup_le fun s => (schWeighted s w f hp).trans ?_
  exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) (sub_nonneg.mpr hp))
    (ENNReal.sum_le_tsum s)

theorem schConcave_tsum (w f : ι → ℝ≥0∞) (hw : ∑' i, w i = 1)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∑' i, w i * f i ^ p ≤ (∑' i, w i * f i)^p := by
  have h := schWeighted_tsum w (fun i => f i ^ p) (one_le_inv₀ hp |>.mpr hp')
  simp_rw [hw,ENNReal.one_rpow,one_mul,← ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',
    ENNReal.rpow_one] at h
  have hh := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at hh

end
end PolydiscLean
