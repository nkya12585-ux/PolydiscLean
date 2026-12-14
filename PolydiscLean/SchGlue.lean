import PolydiscLean.SchPieces
open ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace PolydiscLean
noncomputable section
variable {ι κ E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : E →L[ℂ] F} {b : HilbertBasis ι ℂ E}

theorem SchSingularBasis.glue (hb : SchSingularBasis T b) (ht : IsCompactOperator T)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1)
    {G : κ → Type} [∀ k, NormedAddCommGroup (G k)] [∀ k, InnerProductSpace ℂ (G k)]
    [∀ k, CompleteSpace (G k)] (P : ∀ k, F →L[ℂ] G k)
    (hp : ∀ x, ∑' k, ‖P k x‖ₑ ^ 2 = ‖x‖ₑ ^ 2)
    {J : κ → Type} (c : ∀ k, HilbertBasis (J k) ℂ E) :
    schSpectralPower T b (2*q) ≤ ∑' k, schSpectralPower ((P k).comp T) (c k) (2*q) := by
  have hn (k : κ) (y : G k) : ‖adjoint (P k) y‖ ≤ ‖y‖ := by
    have h : ‖P k‖ ≤ 1 := by
      refine (P k).opNorm_le_bound zero_le_one fun x => ?_
      have hh : ‖P k x‖ₑ ^ 2 ≤ ‖x‖ₑ ^ 2 :=
        by rw [← hp x]; exact ENNReal.le_tsum (f := fun j => ‖P j x‖ₑ ^ 2) k
      rw [one_mul]
      have he := ENNReal.toReal_mono (by finiteness) hh
      simp only [ENNReal.toReal_pow,toReal_enorm] at he
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
    refine ((adjoint (P k)).le_opNorm y).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  have hk (k : κ) : IsCompactOperator ((P k).comp T) := ht.clm_comp (P k)
  obtain ⟨_,a,ha⟩ := schAdjoint_basis T ht
  choose L u hu using fun k => schAdjoint_basis ((P k).comp T) (hk k)
  rw [hb.dual ha (by positivity)]
  refine (ha.pieces hq hl P hp hn u).trans ?_
  refine ENNReal.tsum_le_tsum fun k => ?_
  obtain ⟨_,v,hv⟩ := schSingularBasis_exists _ (hk k)
  have h := hv.dual (hu k) (show 0 < 2*q by positivity)
  rw [adjoint_comp] at h
  exact h.symm.trans_le (hv.concave (c k) hq hl)

end
end PolydiscLean


