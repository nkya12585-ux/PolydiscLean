import PolydiscLean.CorPairsEstimate
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packP (R : SchIndex d) := schPoisson (schCenter R)
def packGram (R S : SchIndex d) := ∫ x, packP R x * packP S x ∂torusMeasure d

theorem packP_pos (R : SchIndex d) (x) : 0 < packP R x :=
  schPoisson_positive (schCenter_mem R) x

theorem packP_cont (R : SchIndex d) : Continuous (packP R) :=
  schPoisson_continuous (schCenter_mem R)

theorem packP_mass (R : SchIndex d) : ∫ x, packP R x ∂torusMeasure d = 1 :=
  schPoisson_mass (schCenter_mem R)

theorem packGram_pos (R S : SchIndex d) : 0 ≤ packGram R S :=
  integral_nonneg fun x => mul_nonneg (packP_pos R x).le (packP_pos S x).le

theorem packGram_symm (R S : SchIndex d) : packGram R S = packGram S R :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem packGram_level (R : SchIndex d) (k : Fin d → ℕ) :
    ∑ u : SchOffset k, schVolume (schAt k u) * packGram R (schAt k u) ≤ (338:ℝ)^d := by
  let F := fun u (x : Torus d) => schVolume (schAt k u) * (packP R x * packP (schAt k u) x)
  have hi (u) : Integrable (F u) (torusMeasure d) :=
    (continuous_const.mul ((packP_cont R).mul (packP_cont _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu : Integrable (packP R) (torusMeasure d) :=
    (packP_cont R).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, packP R x * 338^d ∂torusMeasure d) = 338^d := by
    rw [integral_mul_const,packP_mass,one_mul]
  refine le_trans ?_ he.le
  simp_rw [packGram,← integral_const_mul]
  rw [← integral_finsetSum _ (fun u _ => hi u)]
  refine integral_mono (integrable_finsetSum _ (fun u _ => hi u)) (hu.mul_const _) ?_
  intro x
  have h := mul_le_mul_of_nonneg_left (schPoisson_sum_pi k x) (packP_pos R x).le
  rw [mul_sum] at h
  refine le_trans ?_ h
  exact sum_le_sum fun u _ => le_of_eq (mul_left_comm _ _ _)

end
end PolydiscLean
