import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
open Module Module.End Submodule Set Filter ContinuousLinearMap
open scoped InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem sch_eigen_basis (A : E →L[ℂ] E) (hc : IsCompactOperator A) (hs : A.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E) (r : ι → ℂ), ∀ i, A (b i) = r i • b i := by
  classical
  let V := fun z : ℂ => eigenspace A.toLinearMap z
  haveI (z : ℂ) : CompleteSpace (V z) :=
    (ContinuousLinearMap.isClosed_eigenspace A z).completeSpace_coe
  choose s b _ using fun z => exists_hilbertBasis ℂ (V z)
  let ι := Σ z : ℂ, ↥(s z)
  let v : ι → E := fun i => (b i.1 i.2 : V i.1)
  have ho : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun z => ⇑(b z)) (fun z => (b z).orthonormal)
  have hd : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hl : (⨆ z, V z) ≤ (ℂ ∙ x)ᗮ := by
      refine iSup_le fun z => ?_
      intro y hy
      rw [mem_orthogonal_singleton_iff_inner_right]
      let L := (innerSL ℂ x).comp (V z).subtypeL
      have hh := ((b z).hasSum_repr ⟨y,hy⟩).mapL L
      have hz (j : s z) : L (b z j) = 0 :=
        inner_left_of_mem_orthogonal (subset_span (show v ⟨z,j⟩ ∈ Set.range v from
          ⟨⟨z,j⟩,rfl⟩)) hx
      simp only [map_smul,hz,smul_zero] at hh
      exact hh.unique hasSum_zero
    have hm : x ∈ (⨆ z, V z)ᗮ := fun y hy => mem_orthogonal_singleton_iff_inner_left.mp (hl hy)
    exact (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs) ▸ hm
  refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot ho hd,fun i => i.1,?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  intro i
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

end
end PolydiscLean
