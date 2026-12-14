import PolydiscLean.SchWeakGeo
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schWeak_strong {α : Type} {f : α → ℝ≥0∞} {q : ℝ}
    (hq : 0 < q) (hf : schWeak f q ≠ ∞) (ht : ∀ i, f i ≠ ∞) :
    ∑' i, (f i)^(2*q) ≠ ∞ := by
  classical
  let S := (schWeak_finite hq hf (by norm_num : (0:ℝ≥0∞) < 1)).toFinset
  let x := 1 + ∑ i ∈ S, f i
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.sum_ne_top.mpr (fun i _ => ht i)⟩
  have hu (i) : f i ≤ x := by
    by_cases hi : 1 < f i
    · have hm : i ∈ S := (Set.Finite.mem_toFinset _).mpr hi
      exact (single_le_sum (f := f) (fun _ _ => bot_le) hm).trans (le_add_of_nonneg_left bot_le)
    · exact (le_of_not_gt hi).trans (le_add_of_nonneg_right bot_le)
  obtain ⟨_,B,_,hb,h⟩ := schWeak_split hq
  have he := (h hf ht hx hx').2 f (fun i _ => ⟨hu i,le_rfl⟩)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hb hf)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) hx')) he

end
end PolydiscLean
