import PolydiscLean.PackComp
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem packWeak_sup {α : Type} (f : α → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (i : α) :
    f i ≤ schWeak f q ^ q⁻¹ := by
  classical
  refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
  have h := schWeak_bound (S := {i}) (t := x) (f := f) q (by simpa using hx)
  simp only [card_singleton,Nat.cast_one,mul_one] at h
  have hl := ENNReal.rpow_le_rpow h (inv_nonneg.mpr hq.le)
  rwa [← ENNReal.rpow_mul,mul_inv_cancel₀ hq.ne',ENNReal.rpow_one] at hl

theorem packWeak_lift {q : ℝ} (hq : 0 < q) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧
    ∀ {α : Type} {f : α → ℝ≥0∞}, schWeak f q ≠ ∞ →
      ∑' i, f i ^ (2*q) ≤ B * (schWeak f q)^2 := by
  obtain ⟨_,B,_,hb,h⟩ := schWeak_split hq
  refine ⟨B,hb,?_⟩
  intro α f hf
  let x := schWeak f q ^ q⁻¹
  have hx : x ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hf
  have hl (i) : f i ≤ x := packWeak_sup f hq i
  by_cases hz : x = 0
  · have he (i) : f i = 0 := le_bot_iff.mp ((hl i).trans_eq hz)
    simp [he,ENNReal.zero_rpow_of_pos (by positivity : 0 < 2*q)]
  have he := (h hf (fun i => ne_top_of_le_ne_top hx (hl i)) (pos_of_ne_zero hz) hx).2
    f (fun i _ => ⟨hl i,le_rfl⟩)
  unfold x at he
  rwa [show 2*q-q = q by ring,← ENNReal.rpow_mul,inv_mul_cancel₀ hq.ne',
    ENNReal.rpow_one,mul_assoc,← sq] at he

end
end PolydiscLean
