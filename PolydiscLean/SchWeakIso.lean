import PolydiscLean.CorWeak
open ContinuousLinearMap
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schWeakIsometry {ι : Type} (I : E →ₗᵢ[ℂ] F) (T : schHardy d →L[ℂ] E)
    (b : HilbertBasis ι ℂ (schHardy d)) (r : ℝ) :
    (SchSingularBasis (I.toContinuousLinearMap.comp T) b ↔ SchSingularBasis T b) ∧
    schWeakPower (I.toContinuousLinearMap.comp T) b r = schWeakPower T b r := by
  have he (x : schHardy d) :
      adjoint (I.toContinuousLinearMap.comp T) ((I.toContinuousLinearMap.comp T) x) =
        adjoint T (T x) := by
    rw [adjoint_comp]
    exact congrArg (adjoint T) (schProjection I (T x))
  have hn (x : schHardy d) : ‖I.toContinuousLinearMap.comp T x‖ = ‖T x‖ := I.norm_map _
  simp only [SchSingularBasis,he,hn,schWeakPower,← ofReal_norm,iff_self,and_self]

theorem schWeakClass_isometry (I : E →ₗᵢ[ℂ] F) (T : schHardy d →L[ℂ] E) (r : ℝ) :
    SchWeakClass (I.toContinuousLinearMap.comp T) r ↔ SchWeakClass T r := by
  have hc : IsCompactOperator (I.toContinuousLinearMap.comp T) ↔ IsCompactOperator T := by
    refine ⟨fun h => ?_,fun h => h.clm_comp I.toContinuousLinearMap⟩
    have he : (adjoint I.toContinuousLinearMap) ∘ (I.toContinuousLinearMap.comp T) = ⇑T :=
      funext fun x => schProjection I (T x)
    rw [← he]
    exact h.clm_comp (adjoint I.toContinuousLinearMap)
  simp only [SchWeakClass,hc,(schWeakIsometry I T _ r).1,(schWeakIsometry I T _ r).2]

theorem schWeakExtension_isometry (I : E →ₗᵢ[ℂ] F) (v : (Fin d → ℕ) → E) (r : ℝ) :
    (∃ U : schHardy d →L[ℂ] F, (∀ a, U (schBasis a) = I (v a)) ∧ SchWeakClass U r) ↔
    (∃ T : schHardy d →L[ℂ] E, (∀ a, T (schBasis a) = v a) ∧ SchWeakClass T r) := by
  constructor
  · rintro ⟨U,hU,hc⟩
    let T := (adjoint I.toContinuousLinearMap).comp U
    have ht (a) : T (schBasis a) = v a := by
      change adjoint I.toContinuousLinearMap (U (schBasis a)) = _
      rw [hU,schProjection]
    refine ⟨T,ht,(schWeakClass_isometry I T r).mp ?_⟩
    have he : I.toContinuousLinearMap.comp T = U := by
      apply schBasis_ext
      intro a
      rw [comp_apply,ht,hU]
      rfl
    rwa [he]
  · rintro ⟨T,ht,hc⟩
    exact ⟨I.toContinuousLinearMap.comp T,fun a => congrArg I (ht a),(schWeakClass_isometry I T r).mpr hc⟩

end
end PolydiscLean
open MeasureTheory Set Filter
open scoped Topology
namespace PolydiscLean
noncomputable section
variable {d m : ℕ} {W : Torus m → Fin d → ℂ} {Φ : (Fin m → ℂ) → Fin d → ℂ}

theorem schWeakPullback_iff (hw : AEMeasurable W (torusMeasure m))
    [IsFiniteMeasure ((torusMeasure m).map W)]
    (hs : ∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) (r : ℝ) :
    (∃ U, SchBoundaryExtension W U ∧ SchWeakClass U r) ↔
    (∃ T, schExtends hs T ∧ SchWeakClass T r) := by
  obtain ⟨I,hi⟩ := schPullback_isometry hw hs
  refine Iff.trans ?_ (schWeakExtension_isometry I (schColumn hs) r)
  refine exists_congr fun U => and_congr ?_ Iff.rfl
  constructor
  · exact fun h a => Lp.ext ((h a).trans (hi a).symm)
  · intro h a
    rw [h a]
    exact hi a

theorem schWeakComp_boundary
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) (r : ℝ) :
    (∃ U, SchCompExtends W U ∧ SchWeakClass U r) ↔
      ∃ T, SchBoundaryExtension W T ∧ SchWeakClass T r := by
  obtain ⟨v,hv⟩ := schOutput_exists hd hΦ ht
  let I := (schHardyBoundary m).subtypeₗᵢ
  have hi (T : schHardy d →L[ℂ] SchBoundaryL2 m) :
      SchBoundaryExtension W T ↔ ∀ a, T (schBasis a) = I (v a) := by
    refine ⟨fun h a => ?_,fun h a => ?_⟩
    · apply Lp.ext
      filter_upwards [h a,hv a] with x hx hy
      exact hx.trans hy.symm
    · rw [h a]
      exact hv a
  have ho (U : schHardy d →L[ℂ] schHardyBoundary m) :
      SchCompExtends W U ↔ ∀ a, U (schBasis a) = v a := by
    refine ⟨fun h a => ?_,fun h a => ?_⟩
    · apply Subtype.ext
      apply Lp.ext
      filter_upwards [h a,hv a] with x hx hy
      exact hx.trans hy.symm
    · rw [h a]
      exact hv a
  simp_rw [hi,ho]
  exact (schWeakExtension_isometry I v r).symm

theorem schWeakComp_iff
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {r : ℝ} (hr : 0 < r) :
    (∃ U, SchCompExtends W U ∧ SchWeakClass U r) ↔
      schWeak (schRatio ((torusMeasure m).map W)) (r/2) ≠ ∞ := by
  obtain ⟨hw,hp,hs⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  exact (schWeakComp_boundary hd hΦ ht r).trans ((schWeakPullback_iff hw hs r).trans (cor_weak hs hr))

end
end PolydiscLean

