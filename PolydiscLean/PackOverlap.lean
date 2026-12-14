import PolydiscLean.PackGram
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def packDisc (i : DyadicIndex) := discPoisson (schNode i)
def packOverlap (i j : DyadicIndex) := ∫ x, packDisc i x * packDisc j x ∂haar1

theorem packDisc_pos (i : DyadicIndex) (x) : 0 < packDisc i x :=
  discPoisson_pos (schNode_lt _) _

theorem packOverlap_pos (i j : DyadicIndex) : 0 ≤ packOverlap i j :=
  integral_nonneg fun x => mul_nonneg (packDisc_pos i x).le (packDisc_pos j x).le

theorem packOverlap_bound (i j : DyadicIndex) :
    scaleWidth j.1 * packOverlap i j ≤ 338 := by
  have h (x) : scaleWidth j.1 * packDisc j x ≤ 338 :=
    (single_le_sum (f := fun k : Fin (2^j.1) => scaleWidth j.1 *
      discPoisson (schNode ⟨j.1,k⟩) x) (fun k _ => mul_nonneg (scaleWidth_pos _).le
        (discPoisson_pos (schNode_lt _) _).le) (mem_univ j.2)).trans (schPoisson_level _ _)
  have hc (l) : Continuous (packDisc l) := continuous_discPoisson (schNode_lt _)
  have hi : Integrable (packDisc i) haar1 := (hc i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, packDisc i x * 338 ∂haar1) = 338 := by
    rw [integral_mul_const,packDisc,discPoisson_mass (schNode_lt _),one_mul]
  refine le_trans ?_ he.le
  rw [packOverlap,← integral_const_mul]
  refine integral_mono (((hc i).mul (hc j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _ ) |>.const_mul _) (hi.mul_const _) ?_
  intro x
  simp only [Pi.mul_apply]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h x) (packDisc_pos i x).le

theorem packOverlap_decay (i j : DyadicIndex) :
    scaleWidth j.1 * packOverlap i j ≤ 338 * scaleWidth (j.1-i.1) := by
  rcases le_total i.1 j.1 with h|h
  · have he : scaleWidth j.1 = scaleWidth (j.1-i.1) * scaleWidth i.1 := by
      rw [scaleWidth,scaleWidth,scaleWidth,← pow_add,Nat.sub_add_cancel h]
    have hs : packOverlap i j = packOverlap j i :=
      integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
    rw [he,mul_assoc,hs,mul_comm 338]
    exact mul_le_mul_of_nonneg_left (packOverlap_bound j i) (scaleWidth_pos _).le
  · rw [Nat.sub_eq_zero_of_le h,show scaleWidth 0 = 1 by simp [scaleWidth],mul_one]
    exact packOverlap_bound i j

end
end PolydiscLean
