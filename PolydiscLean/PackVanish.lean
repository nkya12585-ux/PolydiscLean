import PolydiscLean.PackSmall
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def openRatioPower (μ : Measure (Fin d → ℂ)) (δ : ℝ) :=
  ⨆ Ω : Set (Torus d), ⨆ _ : IsOpen Ω, ⨆ _ : 0 < torusMeasure d Ω,
    ⨆ _ : torusMeasure d Ω ≤ ENNReal.ofReal δ, μ (openTent Ω) / torusMeasure d Ω

theorem packVanish (μ : Measure (Fin d → ℂ)) (ho : ∀ᵐ w ∂μ, w ∈ polydisc d)
    {q : ℝ} (hq : 1 ≤ q) (hf : schCellSum μ q ≠ ∞) :
    Tendsto (openRatioPower μ) (𝓝[>] 0) (𝓝 0) := by
  have hq' := zero_lt_one.trans_le hq
  have ht := (packSup_zero μ hq' hf).ennrpow_const q⁻¹
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht
  have hc : packCost d * packBound d q ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (packBound_finite d hq')
  have h := ENNReal.Tendsto.const_mul ht (Or.inr hc)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro δ
  refine iSup_le fun Ω => iSup_le fun hΩ => iSup_le fun hpos => iSup_le fun hδ => ?_
  apply (ENNReal.div_le_iff hpos.ne' (measure_ne_top _ _)).mpr
  refine (packWeight_bound μ ho hq hf hΩ.measurableSet).trans ?_
  refine mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum ?_)
    (by positivity))) le_rfl
  intro R
  exact ENNReal.rpow_le_rpow (le_iSup_of_le Ω (le_iSup_of_le hΩ.measurableSet
    (le_iSup_of_le hδ le_rfl))) hq'.le

theorem packLift {α : Type} (f : α → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    ∑' i, f i ^ (p+1) ≤ (∑' i, f i ^ p) ^ (1+p⁻¹) := by
  let S := ∑' i, f i ^ p
  rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity),ENNReal.rpow_one,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [ENNReal.rpow_add_of_nonneg _ _ hp.le zero_le_one,ENNReal.rpow_one]
  have h := ENNReal.rpow_le_rpow (ENNReal.le_tsum (f := fun j => f j ^ p) i)
    (inv_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul,mul_inv_cancel₀ hp.ne',ENNReal.rpow_one] at h
  exact mul_le_mul' le_rfl h

end
end PolydiscLean
