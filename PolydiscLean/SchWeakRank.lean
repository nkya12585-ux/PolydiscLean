import PolydiscLean.SchWeakCount
open MeasureTheory Finset Module
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι κ τ : Type}

theorem schWeak_rank (b : HilbertBasis ι ℂ E) (a : HilbertBasis κ ℂ E)
    (c : HilbertBasis τ ℂ E) (S : Finset ι) (A : Finset κ) (B : Finset τ)
    (h : ∀ x : E, (∀ i ∉ S, ⟪b i,x⟫_ℂ = 0) → (∀ i ∈ A, ⟪a i,x⟫_ℂ = 0) →
      (∀ i ∈ B, ⟪c i,x⟫_ℂ = 0) → x = 0) :
    S.card ≤ A.card + B.card := by
  classical
  let L : (↥S → ℂ) →ₗ[ℂ] E :=
    { toFun := fun u => ∑ i : ↥S, u i • b i
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  let M : (↥S → ℂ) →ₗ[ℂ] ((↥A → ℂ) × (↥B → ℂ)) :=
    (LinearMap.pi (fun i : ↥A => (innerSL ℂ (a i)).toLinearMap.comp L)).prod
      (LinearMap.pi (fun i : ↥B => (innerSL ℂ (c i)).toLinearMap.comp L))
  have hi : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).mpr ?_
    intro u hu
    have hl : L u = 0 := by
      refine h _ ?_ (fun i hi => congrFun (congrArg Prod.fst hu) ⟨i,hi⟩)
        (fun i hi => congrFun (congrArg Prod.snd hu) ⟨i,hi⟩)
      intro i hi
      change ⟪b i,∑ j : ↥S, u j • b j⟫_ℂ = 0
      rw [inner_sum]
      refine sum_eq_zero fun j _ => ?_
      rw [inner_smul_right,b.orthonormal.inner_eq_zero
        (show i ≠ j.val from fun e => hi (e.symm ▸ j.property)),mul_zero]
    have ho := b.orthonormal.comp (fun i : ↥S => i.val) Subtype.val_injective
    funext i
    have he := ho.inner_right_sum u (mem_univ i)
    change ⟪b i,L u⟫_ℂ = u i at he
    rw [hl,inner_zero_right] at he
    exact he.symm
  simpa only [finrank_prod,finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hi

end
end PolydiscLean

