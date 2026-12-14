import PolydiscLean.ThreePeriods
open MeasureTheory Set AddCircle Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def cutLift (f : Circle1 → ℂ) : ℝ → ℂ :=
  (Ioc (-1:ℝ) 2).indicator (fun y => f (y : Circle1))

theorem cutLift_norm {N : ℕ} (f : Fin N → Circle1 → ℂ) (hf : ∀ i, Measurable (f i))
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    (∫⁻ y, (∑ i, ‖cutLift (f i) y‖ₑ ^ b) ^ (a/b) ∂volume) ≤
      3 * ∫⁻ x, (∑ i, ‖f i x‖ₑ ^ b) ^ (a/b) ∂haar1 := by
  let F : Circle1 → ℝ≥0∞ := fun x => (∑ i, ‖f i x‖ₑ ^ b) ^ (a/b)
  have hF : Measurable F :=
    (Finset.measurable_sum _ (fun i _ => (hf i).eNorm.pow_const b)).pow_const _
  have e (y : ℝ) : (∑ i, ‖cutLift (f i) y‖ₑ ^ b) ^ (a/b) =
      (Ioc (-1:ℝ) 2).indicator (fun z => F (z : Circle1)) y := by
    by_cases h : y ∈ Ioc (-1:ℝ) 2
    · simp [cutLift,h,F]
    · simp [cutLift,h,ENNReal.zero_rpow_of_pos (show 0 < b by linarith),
        ENNReal.zero_rpow_of_pos (show 0 < a/b by positivity)]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Ioc]
  exact lift_three_periods F hF

theorem periodic_maximal_bound {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (f : Fin N → Circle1 → ℂ),
    (∀ i, Measurable (f i)) →
    (∫⁻ x, (∑ i, ‖f i x‖ₑ ^ b) ^ (a/b) ∂haar1) < ∞ →
    (∫⁻ y in Ioc (0:ℝ) 1, (∑ i, centeredMax (cutLift (f i)) y ^ b) ^ (a/b) ∂volume) ≤
      C * ∫⁻ x, (∑ i, ‖f i x‖ₑ ^ b) ^ (a/b) ∂haar1 := by
  obtain ⟨C,_,h⟩ := deleavalKriegler a b ha hb
  refine ⟨ENNReal.ofReal C * 3,by finiteness,?_⟩
  intro N f hf hfin
  have hl := cutLift_norm f hf ha hb
  have hm : ∀ i, Measurable (cutLift (f i)) := fun i =>
    ((hf i).comp AddCircle.measurable_mk').indicator measurableSet_Ioc
  have ht := hl.trans_lt (ENNReal.mul_lt_top (by finiteness) hfin)
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans
    ((h N (fun i => cutLift (f i)) hm ht).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul' le_rfl hl
end
end PolydiscLean
