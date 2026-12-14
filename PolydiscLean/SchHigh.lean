import PolydiscLean.SchTest
open Finset
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def schHigh (b : HilbertBasis ι ℂ E) (s : Finset ι) (x : E) :=
  ∑ i ∈ s, ⟪b i,x⟫_ℂ • b i

theorem schHigh_bound (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (s : Finset ι)
    {x : E} (hx : ‖x‖ = 1) :
    ‖T (schHigh b s x)‖ₑ ^ 2 ≤ ∑ i ∈ s, ‖T (b i)‖ₑ ^ 2 := by
  have h : ‖T (schHigh b s x)‖ ≤ ∑ i ∈ s, ‖⟪b i,x⟫_ℂ‖ * ‖T (b i)‖ := by
    rw [schHigh,map_sum]
    refine (norm_sum_le _ _).trans_eq ?_
    exact sum_congr rfl fun i _ => by rw [map_smul,norm_smul]
  have h1 := b.orthonormal.sum_inner_products_le (s := s) x
  rw [hx,one_pow] at h1
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq s (fun i => ‖⟪b i,x⟫_ℂ‖) (fun i => ‖T (b i)‖))
  have h3 := h2.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h1)
  have h4 := ENNReal.ofReal_le_ofReal h3
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h4
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using h4

theorem SchSingularBasis.low_bound {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}
    (hb : SchSingularBasis T b) {s : Finset ι} {δ : ℝ≥0∞}
    (hs : ∀ i ∉ s, ‖T (b i)‖ₑ^2 ≤ δ) {x : E} (hx : ‖x‖ = 1) :
    ‖T (x - schHigh b s x)‖ₑ^2 ≤ δ := by
  have he (i : ι) : ‖⟪b i,x - schHigh b s x⟫_ℂ‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ 2 ≤
      ‖⟪b i,x⟫_ℂ‖ₑ ^ 2 * δ := by
    rw [inner_sub_right,schHigh]
    by_cases hi : i ∈ s
    · rw [b.orthonormal.inner_right_sum _ hi,sub_self]
      simp
    · rw [inner_sum,sum_eq_zero (fun j hj => by
        rw [inner_smul_right,b.orthonormal.inner_eq_zero (show i ≠ j from
          fun e => hi (e ▸ hj)),mul_zero]),sub_zero]
      exact mul_le_mul' le_rfl (hs i hi)
  rw [← hb.diagonal]
  refine (ENNReal.tsum_le_tsum he).trans_eq ?_
  rw [ENNReal.tsum_mul_right,schParseval,← ofReal_norm,hx,ENNReal.ofReal_one,one_pow,one_mul]

end
end PolydiscLean
