import PolydiscLean.SchAverage
import Mathlib.Analysis.MeanInequalitiesPow
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem sch_subadditive {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {q : ℝ}
    (hq : 0 < q) (hq' : q ≤ 1) : (∑ i ∈ s, f i)^q ≤ ∑ i ∈ s, (f i)^q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq').trans (add_le_add le_rfl ih)

variable {d : ℕ}

theorem schAverage_power (f : SchIndex d → ℝ≥0∞) (h : Fin d → ℕ) (R : SchIndex d)
    {q : ℝ} (hq : 0 < q) :
    schAverage f h R ^ q ≤ (schFactor h)⁻¹ ^ (min q 1) *
      ∑ k : SchOffset h, f (schChild R h k) ^ q := by
  rw [schAverage,ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rcases le_total q 1 with hq'|hq'
  · rw [min_eq_left hq']
    exact mul_le_mul' le_rfl (sch_subadditive _ _ hq hq')
  rw [min_eq_right hq',ENNReal.rpow_one]
  have he := ENNReal.rpow_sum_le_const_mul_sum_rpow univ (fun k => f (schChild R h k)) hq'
  rw [card_univ,schOffset_card] at he
  refine (mul_le_mul' le_rfl he).trans ?_
  rw [← mul_assoc,ENNReal.inv_rpow,ENNReal.rpow_sub _ _ (schFactor_pos h).ne' (schFactor_finite h),
    ENNReal.rpow_one,div_eq_mul_inv,← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.rpow_pos (schFactor_pos h) (schFactor_finite h)).ne'
      (ENNReal.rpow_ne_top_of_nonneg hq.le (schFactor_finite h)),one_mul]

theorem schAverage_sum (f : SchIndex d → ℝ≥0∞) (h : Fin d → ℕ)
    {q : ℝ} (hq : 0 < q) :
    (∑' R, schAverage f h R ^ q) ≤ (schFactor h)⁻¹ ^ (min q 1) * ∑' R, f R ^ q := by
  refine (ENNReal.tsum_le_tsum fun R => schAverage_power f h R hq).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (schChild_sum_le (fun R => f R ^ q) h)

def schExponent (q : ℝ) := min 1 (1/q)

theorem schExponent_pos {q : ℝ} (hq : 0 < q) : 0 < schExponent q := by
  unfold schExponent
  positivity

theorem sch_minkowski {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : κ → ι → ℝ≥0∞)
    {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ s, (∑ k ∈ t, f k i)^q) ^ schExponent q ≤
      ∑ k ∈ t, (∑ i ∈ s, f k i ^ q) ^ schExponent q := by
  classical
  rcases le_total q 1 with hq'|hq'
  · have he : schExponent q = 1 := min_eq_left ((le_div_iff₀ hq).mpr (by simpa))
    simp only [he,ENNReal.rpow_one]
    rw [sum_comm (s := t)]
    exact sum_le_sum fun i _ => sch_subadditive _ _ hq hq'
  have he : schExponent q = 1/q := min_eq_right ((div_le_iff₀ hq).mpr (by simpa))
  rw [he]
  induction t using Finset.induction_on with
  | empty => simp [hq]
  | @insert k t hk ih =>
    simp_rw [sum_insert hk]
    exact (ENNReal.Lp_add_le s (f k) (fun i => ∑ j ∈ t, f j i) hq').trans
      (add_le_add le_rfl ih)

end
end PolydiscLean

