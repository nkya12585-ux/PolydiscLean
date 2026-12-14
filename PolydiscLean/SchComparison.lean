import PolydiscLean.SchGeometric
open MeasureTheory Filter Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def schWindowSum {d : ℕ} (μ : Measure (Fin d → ℂ)) (q : ℝ) :=
  ∑' R, schRatio μ R ^ q

def schCellSum {d : ℕ} (μ : Measure (Fin d → ℂ)) (q : ℝ) :=
  ∑' R, schCellRatio μ R ^ q

theorem schCellSum_le {d : ℕ} (μ : Measure (Fin d → ℂ)) {q : ℝ} (hq : 0 < q) :
    schCellSum μ q ≤ schWindowSum μ q :=
  ENNReal.tsum_le_tsum fun R => ENNReal.rpow_le_rpow (schCell_le μ R) hq.le

theorem sch_window_comparison (d : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ μ : Measure (Fin d → ℂ),
      (∀ᵐ w ∂μ, w ∈ polydisc d) →
      schCellSum μ q ≤ schWindowSum μ q ∧ schWindowSum μ q ≤ C * schCellSum μ q := by
  let r := schExponent q
  have hr : 0 < r := schExponent_pos hq
  let A := fun h : Fin d → ℕ => (schFactor h)⁻¹ ^ (min q 1 * r)
  have hA : (∑' h, A h) ≠ ∞ := sch_factor_sum_ne_top d (by positivity)
  refine ⟨(∑' h, A h) ^ r⁻¹,ENNReal.rpow_ne_top_of_nonneg (by positivity) hA,?_⟩
  intro μ hμ
  refine ⟨schCellSum_le μ hq,?_⟩
  have hh : schWindowSum μ q ^ r ≤ (∑' h, A h) * schCellSum μ q ^ r := by
    refine (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum
      (fun R => ENNReal.rpow_le_rpow (sch_mass_cover μ hμ R) hq.le)) hr.le).trans ?_
    refine (sch_minkowski_tsum (schAverage (schCellRatio μ)) hq).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun h => ?_
    refine (ENNReal.rpow_le_rpow (schAverage_sum (schCellRatio μ) h hq) hr.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,← ENNReal.rpow_mul] <;> rfl
  have h := ENNReal.rpow_le_rpow hh (inv_nonneg.mpr hr.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
    ← ENNReal.rpow_mul,← ENNReal.rpow_mul,mul_inv_cancel₀ hr.ne',ENNReal.rpow_one,ENNReal.rpow_one] at h

theorem sch_sum_iff {d : ℕ} {q : ℝ} (hq : 0 < q)
    (μ : Measure (Fin d → ℂ)) (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) :
    schWindowSum μ q ≠ ∞ ↔ (∀ᵐ w ∂μ, w ∈ polydisc d) ∧ schCellSum μ q ≠ ∞ := by
  obtain ⟨C,hC,H⟩ := sch_window_comparison d hq
  exact ⟨fun h => ⟨sch_open_support μ hc hq h,ne_top_of_le_ne_top h (schCellSum_le μ hq)⟩,
    fun h => ne_top_of_le_ne_top (ENNReal.mul_ne_top hC h.2) (H μ h.1).2⟩

theorem schWindowSum_bidisc (μ : Measure (Fin 2 → ℂ)) (q : ℝ) :
    schWindowSum μ q = ∑' R, dyadicRatio μ R ^ q := by
  unfold schWindowSum
  simp_rw [schBidisc_eq]
  exact (finTwoArrowEquiv DyadicIndex).tsum_eq (fun R => dyadicRatio μ R ^ q)

end
end PolydiscLean
