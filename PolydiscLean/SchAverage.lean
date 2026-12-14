import PolydiscLean.SchCover
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {d : ℕ}

def schAverage (f : SchIndex d → ℝ≥0∞) (h : Fin d → ℕ) (R : SchIndex d) :=
  (schFactor h)⁻¹ * ∑ k : SchOffset h, f (schChild R h k)

theorem schFactor_pos (h : Fin d → ℕ) : 0 < schFactor h := by unfold schFactor; positivity

theorem schFactor_finite (h : Fin d → ℕ) : schFactor h ≠ ∞ := by unfold schFactor; finiteness

theorem sch_mass_cover (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d)
    (R : SchIndex d) :
    schRatio μ R ≤ ∑' h, schAverage (schCellRatio μ) h R := by
  have hm : μ (schBox R) ≤ ∑' h : Fin d → ℕ, ∑ k : SchOffset h, μ (schCell (schChild R h k)) := by
    have h : μ (schBox R) ≤ μ (schBox R ∩ polydisc d) :=
      measure_mono_ae (hμ.mono fun _ hw hr => ⟨hr,hw⟩)
    refine (h.trans (measure_mono (schChild_cover R))).trans ((measure_iUnion_le _).trans ?_)
    refine ENNReal.tsum_le_tsum fun h => ?_
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := μ) (fun k => schCell (schChild R h k)))
  refine (ENNReal.div_le_div_right hm (ENNReal.ofReal (schVolume R))).trans ?_
  rw [div_eq_mul_inv,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun h => ?_
  rw [schAverage,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have he : schCellRatio μ (schChild R h k) * ENNReal.ofReal (schVolume (schChild R h k)) =
      μ (schCell (schChild R h k)) :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne' ENNReal.ofReal_ne_top
  rw [← he,schChild_volume,mul_comm (ENNReal.ofReal (schVolume R)),mul_assoc,
    mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne'
      ENNReal.ofReal_ne_top,mul_one,mul_comm]

theorem schChild_sum_le (f : SchIndex d → ℝ≥0∞) (h : Fin d → ℕ) :
    (∑' R, ∑ k : SchOffset h, f (schChild R h k)) ≤ ∑' R, f R := by
  simpa only [tsum_fintype] using (ENNReal.tsum_prod (f := fun R k => f (schChild R h k))).symm.trans_le
      (tsum_comp_le_tsum_of_injective (schChild_injective h) f)

end
end PolydiscLean

