import PolydiscLean.PackOverlap
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packEntry (R S : SchIndex d) := ENNReal.ofReal (schVolume S * packGram R S)

theorem packEntry_sum (R : SchIndex d) (k : Fin d → ℕ) :
    ∑ u : SchOffset k, packEntry R (schAt k u) ≤ (338:ℝ≥0∞)^d := by
  unfold packEntry
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (schVolume_pos _).le (packGram_pos _ _))]
  simpa only [ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 338),ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (packGram_level R k)

theorem packGram_prod (R S : SchIndex d) :
    packGram R S = ∏ j, packOverlap (R j) (S j) := by
  unfold packGram packP schPoisson schCenter
  simp_rw [← prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (fun j x => packDisc (R j) x * packDisc (S j) x)

theorem packEntry_decay (R S : SchIndex d) :
    packEntry R S ≤ (338:ℝ≥0∞)^d * (schFactor (schLevel S - schLevel R))⁻¹ := by
  rw [packEntry,packGram_prod,schVolume,← prod_mul_distrib]
  have h := prod_le_prod₀ (s := univ) (fun j _ => mul_nonneg (scaleWidth_pos (S j).1).le
    (packOverlap_pos (R j) (S j))) (fun j _ => packOverlap_decay (R j) (S j))
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 338),ENNReal.ofReal_ofNat]
  congr 1
  exact schVolume_level (schLevel S - schLevel R) (fun _ => ⟨0,by positivity⟩)

end
end PolydiscLean
