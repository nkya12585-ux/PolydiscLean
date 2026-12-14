import PolydiscLean.SchParseval
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem SchSingularBasis.diagonal {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}
    (hb : SchSingularBasis T b) (x : E) :
    ∑' i, ‖⟪b i,x⟫_ℂ‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ 2 = ‖T x‖ₑ ^ 2 := by
  have h := b.hasSum_inner_mul_inner x (adjoint T (T x))
  have he (i : ι) : ⟪x,b i⟫_ℂ * ⟪b i,adjoint T (T x)⟫_ℂ =
      ((‖⟪b i,x⟫_ℂ‖ ^ 2 * ‖T (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [adjoint_inner_right,← adjoint_inner_left,hb i,inner_smul_left,Complex.conj_ofReal,
      ← inner_conj_symm x (b i),Complex.ofReal_mul]
    rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,mul_comm]
  rw [adjoint_inner_right,inner_self_eq_norm_sq_to_K] at h
  simp_rw [he] at h
  have hr : HasSum (fun i => ‖⟪b i,x⟫_ℂ‖ ^ 2 * ‖T (b i)‖ ^ 2) (‖T x‖ ^ 2) := by
    apply Complex.hasSum_ofReal.mp
    rw [Complex.ofReal_pow]
    exact h
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    hr.summable
  rw [hr.tsum_eq] at ht
  simpa only [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using ht.symm

end
end PolydiscLean
