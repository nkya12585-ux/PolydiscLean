import PolydiscLean.SchDual
open Set Submodule
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schInsert {s : Set E} (hs : Orthonormal ℂ (Subtype.val : s → E))
    {x : E} (hx : ‖x‖ = 1) (ho : x ∈ (span ℂ s)ᗮ) :
    Orthonormal ℂ (Subtype.val : ↥(insert x s : Set E) → E) := by
  constructor
  · rintro ⟨y,hy⟩
    rcases hy with rfl|hy
    · exact hx
    · exact hs.1 ⟨y,hy⟩
  · rintro ⟨y,hy⟩ ⟨z,hz⟩ h
    have hn : y ≠ z := fun e => h (Subtype.ext e)
    change ⟪y,z⟫_ℂ = 0
    rcases hy with rfl|hy <;> rcases hz with rfl|hz
    · exact (hn rfl).elim
    · exact inner_left_of_mem_orthogonal (subset_span hz) ho
    · exact inner_right_of_mem_orthogonal (subset_span hy) ho
    · exact hs.2 (show (⟨y,hy⟩ : s) ≠ ⟨z,hz⟩ from fun e => hn (congrArg Subtype.val e))

theorem schLarge_set (T : E →L[ℂ] F) {r : ℝ} (hr : 0 < r)
    (h : ∀ (s : Set E) (b : HilbertBasis s ℂ E), schSpectralPower T b r ≠ ∞)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Set E, s.Finite ∧ ∀ x ∈ (span ℂ s)ᗮ, ‖x‖ = 1 → ‖T x‖ ≤ δ := by
  let S := {s : Set E | Orthonormal ℂ (Subtype.val : s → E) ∧ ∀ x ∈ s, δ < ‖T x‖}
  have hm : ∃ s, ∅ ⊆ s ∧ Maximal (· ∈ S) s := by
    refine zorn_subset_nonempty S ?_ ∅ ⟨orthonormal_empty ℂ E,by simp⟩
    refine fun c hc cc _ => ⟨⋃₀ c,⟨?_,?_⟩,fun _ => Set.subset_sUnion_of_mem⟩
    · exact orthonormal_sUnion_of_directed cc.directedOn fun x hxc => (hc hxc).1
    · intro x hx
      obtain ⟨t,ht,hxt⟩ := Set.mem_sUnion.mp hx
      exact (hc ht).2 x hxt
  obtain ⟨s,_,hs⟩ := hm
  have ho := hs.1.1
  obtain ⟨w,b,hw,hb⟩ := ho.exists_hilbertBasis_extension
  have hf := ENNReal.finite_const_le_of_tsum_ne_top (h w b) (ε := ENNReal.ofReal δ ^ r)
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hd) ENNReal.ofReal_ne_top).ne'
  refine ⟨s,(hf.image Subtype.val).subset ?_,?_⟩
  · intro x hx
    refine ⟨⟨x,hw hx⟩,?_,rfl⟩
    change ENNReal.ofReal δ ^ r ≤ ‖T (b ⟨x,hw hx⟩)‖ₑ ^ r
    rw [hb,← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hs.1.2 x hx).le) hr.le
  · intro x hx hn
    by_contra! hgt
    have hi : insert x s ∈ S := by
      refine ⟨schInsert ho hn hx,?_⟩
      rintro y (rfl|hy)
      · exact hgt
      · exact hs.1.2 y hy
    have he := hs.eq_of_ge hi (subset_insert x s)
    have hxs : x ∈ s := he.symm ▸ mem_insert x s
    have h0 := inner_right_of_mem_orthogonal (subset_span hxs) hx
    exact (by simpa [inner_self_eq_zero.mp h0] using hn : False)

end
end PolydiscLean
open Set Submodule ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem schCompact_of_all_bases (T : E →L[ℂ] F) {r : ℝ} (hr : 0 < r)
    (h : ∀ (s : Set E) (b : HilbertBasis s ℂ E), schSpectralPower T b r ≠ ∞) :
    IsCompactOperator T := by
  have hc : IsClosed {S : E →L[ℂ] F | IsCompactOperator S} :=
    isClosed_setOfPred_isCompactOperator
  apply hc.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,hs,hsmall⟩ := schLarge_set T hr h (half_pos hε)
  let K := span ℂ s
  haveI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ hs
  let S := T.comp K.starProjection
  have hk : IsCompactOperator S :=
    (isCompactOperator_of_locallyCompactSpace_rng (T.comp K.subtypeL)).comp_clm
      K.orthogonalProjectionOnto
  refine ⟨S,hk,?_⟩
  let U := T.comp Kᗮ.subtypeL
  have hu : ‖U‖ ≤ ε/2 := by
    apply opNorm_le_of_unit_norm (half_pos hε).le
    intro x hx
    exact hsmall x x.property hx
  have he : T - S = U.comp Kᗮ.orthogonalProjectionOnto := by
    ext x
    change T x - T (K.starProjection x) = T (Kᗮ.starProjection x)
    rw [starProjection_orthogonal_val,map_sub]
  rw [dist_eq_norm,he]
  exact ((U.opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    Kᗮ.orthogonalProjectionOnto_norm_le).trans hu)).trans_lt (half_lt_self hε)

end
end PolydiscLean

