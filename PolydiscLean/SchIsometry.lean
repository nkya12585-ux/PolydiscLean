import PolydiscLean.SchTwo
open ContinuousLinearMap
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schBasis_ext {T U : schHardy d →L[ℂ] E} (h : ∀ a, T (schBasis a) = U (schBasis a)) :
    T = U := by
  ext x
  have hs := (schHardyBasis d).hasSum_repr x
  have ht := hs.mapL T
  have hu := hs.mapL U
  simp only [map_smul,schHardyBasis_eq,h] at ht
  simp only [map_smul,schHardyBasis_eq] at hu
  exact ht.unique hu

theorem schProjection (I : E →ₗᵢ[ℂ] F) (x : E) :
    adjoint I.toContinuousLinearMap (I x) = x := by
  exact DFunLike.congr_fun I.adjoint_comp_self x

theorem schIsometry {ι : Type} (I : E →ₗᵢ[ℂ] F) (T : schHardy d →L[ℂ] E)
    (b : HilbertBasis ι ℂ (schHardy d)) (r : ℝ) :
    (SchSingularBasis (I.toContinuousLinearMap.comp T) b ↔ SchSingularBasis T b) ∧
    schSpectralPower (I.toContinuousLinearMap.comp T) b r = schSpectralPower T b r := by
  have he (x : schHardy d) :
      adjoint (I.toContinuousLinearMap.comp T) ((I.toContinuousLinearMap.comp T) x) =
        adjoint T (T x) := by
    rw [adjoint_comp]
    exact congrArg (adjoint T) (schProjection I (T x))
  have hn (x : schHardy d) : ‖I.toContinuousLinearMap.comp T x‖ = ‖T x‖ := I.norm_map _
  simp only [SchSingularBasis,he,hn,schSpectralPower,← ofReal_norm,iff_self,and_self]

theorem schClass_isometry (I : E →ₗᵢ[ℂ] F) (T : schHardy d →L[ℂ] E) (r : ℝ) :
    SchClass (I.toContinuousLinearMap.comp T) r ↔ SchClass T r := by
  have hc : IsCompactOperator (I.toContinuousLinearMap.comp T) ↔ IsCompactOperator T := by
    refine ⟨fun h => ?_,fun h => h.clm_comp I.toContinuousLinearMap⟩
    have he : (adjoint I.toContinuousLinearMap) ∘ (I.toContinuousLinearMap.comp T) = ⇑T :=
      funext fun x => schProjection I (T x)
    rw [← he]
    exact h.clm_comp (adjoint I.toContinuousLinearMap)
  simp only [SchClass,hc,(schIsometry I T _ r).1,(schIsometry I T _ r).2]

theorem schExtension_isometry (I : E →ₗᵢ[ℂ] F) (v : (Fin d → ℕ) → E) (r : ℝ) :
    (∃ U : schHardy d →L[ℂ] F, (∀ a, U (schBasis a) = I (v a)) ∧ SchClass U r) ↔
    (∃ T : schHardy d →L[ℂ] E, (∀ a, T (schBasis a) = v a) ∧ SchClass T r) := by
  constructor
  · rintro ⟨U,hU,hc⟩
    let T := (adjoint I.toContinuousLinearMap).comp U
    have ht (a) : T (schBasis a) = v a := by
      change adjoint I.toContinuousLinearMap (U (schBasis a)) = _
      rw [hU,schProjection]
    refine ⟨T,ht,(schClass_isometry I T r).mp ?_⟩
    have he : I.toContinuousLinearMap.comp T = U := by
      apply schBasis_ext
      intro a
      rw [comp_apply,ht,hU]
      rfl
    rwa [he]
  · rintro ⟨T,ht,hc⟩
    exact ⟨I.toContinuousLinearMap.comp T,fun a => congrArg I (ht a),(schClass_isometry I T r).mpr hc⟩

end
end PolydiscLean
