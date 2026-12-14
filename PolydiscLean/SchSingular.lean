import PolydiscLean.SchSpectral
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def SchSingularBasis {ι : Type} (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) :=
  ∀ i, adjoint T (T (b i)) = ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) • b i

theorem schSingularBasis_exists (T : E →L[ℂ] F) (hc : IsCompactOperator T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E), SchSingularBasis T b := by
  let A := (adjoint T).comp T
  have hs : A.IsSymmetric := by
    intro x y
    change ⟪adjoint T (T x),y⟫_ℂ = ⟪x,adjoint T (T y)⟫_ℂ
    rw [adjoint_inner_left,adjoint_inner_right]
  obtain ⟨ι,b,r,hr⟩ := sch_eigen_basis A (hc.clm_comp (adjoint T)) hs
  refine ⟨ι,b,fun i => ?_⟩
  have he := congrArg (fun y => ⟪b i,y⟫_ℂ) (hr i)
  change ⟪b i,adjoint T (T (b i))⟫_ℂ = ⟪b i,r i • b i⟫_ℂ at he
  rw [adjoint_inner_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,b.orthonormal.1 i] at he
  have hh : ((‖T (b i)‖ ^ 2 : ℝ) : ℂ) = r i := by simpa using he
  rw [hh]
  exact hr i

def schSpectralPower {ι : Type} (T : E →L[ℂ] F) (b : HilbertBasis ι ℂ E) (r : ℝ) :=
  ∑' i, ‖T (b i)‖ₑ ^ r

def SchClass (T : E →L[ℂ] F) (r : ℝ) :=
  IsCompactOperator T ∧ ∃ (ι : Type) (b : HilbertBasis ι ℂ E),
    SchSingularBasis T b ∧ schSpectralPower T b r ≠ ∞

end
end PolydiscLean
