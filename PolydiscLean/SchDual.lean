import PolydiscLean.SchJensen
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {ι κ E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E} {c : HilbertBasis κ ℂ F}

theorem schAdjoint_basis (T : E →L[ℂ] F) (ht : IsCompactOperator T) :
    ∃ (κ : Type) (c : HilbertBasis κ ℂ F), SchSingularBasis (adjoint T) c := by
  let A := T.comp (adjoint T)
  have hs : A.IsSymmetric := by
    intro x y
    change ⟪T (adjoint T x),y⟫_ℂ = ⟪x,T (adjoint T y)⟫_ℂ
    rw [← adjoint_inner_right T,← adjoint_inner_left T]
  obtain ⟨κ,c,r,hr⟩ := sch_eigen_basis A (ht.comp_clm (adjoint T)) hs
  refine ⟨κ,c,fun i => ?_⟩
  have he := congrArg (fun y => ⟪c i,y⟫_ℂ) (hr i)
  change ⟪c i,T (adjoint T (c i))⟫_ℂ = ⟪c i,r i • c i⟫_ℂ at he
  rw [← adjoint_inner_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,c.orthonormal.1 i] at he
  have hh : ((‖adjoint T (c i)‖ ^ 2 : ℝ) : ℂ) = r i := by simpa using he
  rw [hh,adjoint_adjoint]
  exact hr i

theorem schSplitPower (x : E) (b : HilbertBasis ι ℂ E) {r : ℝ} (hr : 0 < r) :
    ‖x‖ₑ ^ r = ∑' i, ‖⟪x,b i⟫_ℂ‖ₑ ^ 2 * ‖x‖ₑ ^ (r-2) := by
  rw [ENNReal.tsum_mul_right,schParseval']
  by_cases h : x = 0
  · simp [h,hr]
  rw [← ENNReal.rpow_two,← ENNReal.rpow_add _ _ (by simpa using h) (by finiteness)]
  ring_nf

theorem SchSingularBasis.dual (hb : SchSingularBasis T b)
    (hc : SchSingularBasis (adjoint T) c) {r : ℝ} (hr : 0 < r) :
    schSpectralPower T b r = schSpectralPower (adjoint T) c r := by
  unfold schSpectralPower
  calc
    _ = ∑' i, ∑' j, ‖⟪T (b i),c j⟫_ℂ‖ₑ ^ 2 * ‖T (b i)‖ₑ ^ (r-2) :=
      tsum_congr fun i => schSplitPower _ c hr
    _ = _ := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun j => ?_
      rw [schSplitPower _ b hr]
      refine tsum_congr fun i => ?_
      rw [← adjoint_inner_right,← ofReal_norm,norm_inner_symm,ofReal_norm]
      by_cases h : ⟪adjoint T (c j),b i⟫_ℂ = 0
      · simp [h]
      have hj := hc j
      rw [adjoint_adjoint] at hj
      have hh := (adjoint_inner_left T (b i) (T (adjoint T (c j)))).trans
        (adjoint_inner_right T (adjoint T (c j)) (T (b i))).symm
      rw [hb i,hj,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
      have hs := Complex.ofReal_injective (mul_right_cancel₀ h hh)
      have hn : ‖T (b i)‖ = ‖adjoint T (c j)‖ := by
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs).symm
      simp only [← ofReal_norm,hn]

end
end PolydiscLean


