import PolydiscLean.CorWeakComp
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {d : ℕ}

theorem schDelete_ratio (μ : Measure (Fin (d+1) → ℂ)) (R : SchIndex (d+1))
    (j : Fin (d+1)) {ρ : ℝ} (hρ : ρ < 1) (hj : 1-ρ ≤ scaleWidth (R j).1) :
    schRatio μ R ≤ (ENNReal.ofReal (1-ρ))⁻¹ *
      schRatio (μ.map (faceDelete j)) (j.removeNth R) := by
  have he : schVolume R = scaleWidth (R j).1 * schVolume (j.removeNth R) :=
    Fin.prod_univ_succAbove (fun i => scaleWidth (R i).1) j
  have hm : μ (schBox R) ≤ μ.map (faceDelete j) (schBox (j.removeNth R)) := by
    rw [Measure.map_apply (faceDelete_measurable j) (measurableSet_schBox _)]
    exact measure_mono fun w hw i => hw (j.succAbove i)
  rw [schRatio,he,ENNReal.ofReal_mul (scaleWidth_pos _).le,schRatio,div_eq_mul_inv,
    div_eq_mul_inv,ENNReal.mul_inv (by left; exact (ENNReal.ofReal_pos.mpr (scaleWidth_pos _)).ne')
      (by left; exact ENNReal.ofReal_ne_top)]
  have hl := ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hj)
  refine (mul_le_mul' hm (mul_le_mul' hl le_rfl)).trans_eq ?_
  exact mul_left_comm _ _ _

theorem schDelete_exists (μ : Measure (Fin (d+1) → ℂ)) {ρ : ℝ}
    (hf : ∀ᵐ w ∂μ, ∃ j, ‖w j‖ ≤ ρ) (R : SchIndex (d+1)) (hr : schRatio μ R ≠ 0) :
    ∃ j, 1-ρ ≤ scaleWidth (R j).1 := by
  by_contra! h
  apply hr
  have hm : μ (schBox R) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hf] with w hw
    rintro hR
    obtain ⟨j,hj⟩ := hw
    have hl := ((schDisc_iff _ _).mp (hR j)).2.1
    linarith [h j]
  rw [schRatio,hm,ENNReal.zero_div]

end
end PolydiscLean

