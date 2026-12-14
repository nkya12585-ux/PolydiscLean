import PolydiscLean.PackDual
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem packTilt_pos (q : ℝ) (R : SchIndex d) : 0 < packTilt q R :=
  ENNReal.rpow_pos (schFactor_pos _) (schFactor_finite _)

theorem packTilt_finite (q : ℝ) (R : SchIndex d) : packTilt q R ≠ ∞ :=
  ENNReal.rpow_ne_top_of_ne_zero (schFactor_pos _).ne' (schFactor_finite _)

theorem packEstimate (w : SchIndex d → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q)
    (hw : ∑' S, w S ^ q ≠ ∞) {g : Torus d → ℝ} (hg : ∀ u : Torus d → ℝ, Continuous u → Integrable (fun x => u x*g x) (torusMeasure d))
    (hg₂ : Integrable (fun x => (g x)^2) (torusMeasure d)) :
    ∑' R, ENNReal.ofReal (schVolume R) * w R * ENNReal.ofReal ((packAvg g R)^2) ≤
      packBound d q * (∑' S, w S ^ q)^q⁻¹ *
        ENNReal.ofReal (∫ x, (g x)^2 ∂torusMeasure d) := by
  let C := packBound d q * (∑' S, w S ^ q)^q⁻¹
  have hq' := zero_lt_one.trans_le hq
  have hc : C ≠ ∞ := ENNReal.mul_ne_top (packBound_finite _ hq')
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hw)
  have hf (S) : w S ≠ ∞ := by
    have hh := ne_top_of_le_ne_top hw (ENNReal.le_tsum (f := fun S => w S ^ q) S)
    intro he
    exact hh (by rw [he,ENNReal.top_rpow_of_pos hq'])
  let W := fun S => schVolume S * (w S).toReal
  let t := fun S : SchIndex d => (packTilt q S).toReal
  have ht (S) : 0 < t S := ENNReal.toReal_pos (packTilt_pos _ _).ne' (packTilt_finite _ _)
  have hW (S) : 0 ≤ W S := mul_nonneg (schVolume_pos _).le ENNReal.toReal_nonneg
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hr (R) : ∑ S ∈ s, packGram R S * W S * t S ≤ C.toReal * t R := by
    have h := (ENNReal.sum_le_tsum s).trans (packRow R w hq)
    have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (packTilt_finite _ _)) h
    have hft (S) : packEntry R S * w S * packTilt q S ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf S)) (packTilt_finite _ _)
    rw [ENNReal.toReal_sum (fun S _ => hft S),ENNReal.toReal_mul] at hu
    refine le_trans ?_ hu
    refine sum_le_sum fun S _ => ?_
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,packEntry,ENNReal.toReal_ofReal
      (mul_nonneg (schVolume_pos _).le (packGram_pos _ _))]
    unfold W t
    exact le_of_eq (by ring)
  have h := packDual s W hg hg₂ ENNReal.toReal_nonneg
    (fun f => packMatrix s packGram W t f packGram_symm packGram_pos hW ht hr)
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg (hW S) (sq_nonneg _)),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hc] at hh
  refine le_trans ?_ hh
  exact sum_le_sum fun S _ => by
    rw [ENNReal.ofReal_mul (hW S),show W S = schVolume S * (w S).toReal from rfl,ENNReal.ofReal_mul (schVolume_pos _).le,ENNReal.ofReal_toReal (hf S)]

end
end PolydiscLean

