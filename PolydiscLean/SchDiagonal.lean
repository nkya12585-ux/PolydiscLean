import PolydiscLean.SchCellUnion
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {d : ℕ}

def schMonomial (a : Fin d → ℕ) (w : Fin d → ℂ) := ∏ j, w j ^ a j

def schDiagonal (w : Fin d → ℂ) := ∏ j, (1 - ‖w j‖ₑ ^ 2)⁻¹

def schHilbertSum (μ : Measure (Fin d → ℂ)) :=
  ∑' a, ∫⁻ w, ‖schMonomial a w‖ₑ ^ 2 ∂μ

theorem schDiagonal_sum (w : Fin d → ℂ) :
    (∑' a, ‖schMonomial a w‖ₑ ^ 2) = schDiagonal w := by
  have h (a : Fin d → ℕ) : ‖schMonomial a w‖ₑ ^ 2 = ∏ j, (‖w j‖ₑ ^ 2) ^ a j := by
    rw [schMonomial,← ofReal_norm,norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),← Finset.prod_pow]
    refine prod_congr rfl fun j _ => ?_
    rw [norm_pow,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,← pow_mul,← pow_mul,mul_comm]
  simp_rw [h]
  exact sch_geometric_pi d _

theorem schHilbertSum_eq (μ : Measure (Fin d → ℂ)) :
    schHilbertSum μ = ∫⁻ w, schDiagonal w ∂μ := by
  have h (a : Fin d → ℕ) : Continuous (schMonomial a) :=
    continuous_finsetProd _ fun j _ => (continuous_apply j).pow _
  unfold schHilbertSum
  simp_rw [← schDiagonal_sum]
  exact (lintegral_tsum fun a => ((h a).measurable.eNorm.pow_const _).aemeasurable).symm

theorem schDiagonal_cell {R : SchIndex d} {w : Fin d → ℂ} (hw : w ∈ schCell R) :
    (2:ℝ≥0∞)⁻¹ ^ d ≤ ENNReal.ofReal (schVolume R) * schDiagonal w ∧
    ENNReal.ofReal (schVolume R) * schDiagonal w ≤ (2:ℝ≥0∞)^d := by
  have h (j : Fin d) : (2:ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (scaleWidth (R j).1) *
      (1-‖w j‖ₑ ^ 2)⁻¹ ∧ ENNReal.ofReal (scaleWidth (R j).1) *
      (1-‖w j‖ₑ ^ 2)⁻¹ ≤ (2:ℝ≥0∞) := by
    obtain ⟨ha,hb⟩ := schDiscBand (hw j)
    have h0 := scaleWidth_pos (R j).1
    have h1 := norm_nonneg (w j)
    have h2 : 0 < 1 - ‖w j‖^2 := by nlinarith
    have hlo : (2:ℝ)⁻¹ ≤ scaleWidth (R j).1 / (1 - ‖w j‖^2) := by
      rw [le_div_iff₀ h2]
      nlinarith [sq_nonneg (1-‖w j‖)]
    have hhi : scaleWidth (R j).1 / (1 - ‖w j‖^2) ≤ 2 := by
      rw [div_le_iff₀ h2]
      nlinarith
    rw [← ofReal_norm,← ENNReal.ofReal_pow h1,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (sq_nonneg _),← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos h2]
    exact ⟨by simpa using ENNReal.ofReal_le_ofReal hlo,by simpa using ENNReal.ofReal_le_ofReal hhi⟩
  rw [schVolume,schDiagonal,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (scaleWidth_pos _).le),
    ← prod_mul_distrib]
  constructor
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      Finset.prod_le_prod' (s := (univ : Finset (Fin d))) (fun j _ => (h j).1)
  · simpa only [prod_const,card_univ,Fintype.card_fin] using
      Finset.prod_le_prod' (s := (univ : Finset (Fin d))) (fun j _ => (h j).2)

end
end PolydiscLean

