import PolydiscLean.SchWeakBands
open MeasureTheory Finset Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem schWeak_small {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : 0 < y) :
    ∃ n : ℕ, x * (2⁻¹:ℝ≥0∞)^n < y := by
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (2⁻¹:ℝ≥0∞) < 1)
  have h := ENNReal.Tendsto.const_mul (a := x) ht (Or.inr hx)
  rw [mul_zero] at h
  exact (h.eventually (gt_mem_nhds hy)).exists

theorem schWeak_high_band {x y : ℝ≥0∞} (hx : 0 < x) (hy : y ≠ ∞) (h : x < y) :
    ∃ n : ℕ, x * 2^n < y ∧ y ≤ 2 * (x * 2^n) := by
  have hh : ∃ n : ℕ, y ≤ x * 2^n := by
    obtain ⟨n,hn⟩ := schWeak_small hy hx
    rw [← ENNReal.inv_pow] at hn
    have hl := mul_le_mul' hn.le (le_refl ((2:ℝ≥0∞)^n))
    rw [mul_assoc,ENNReal.inv_mul_cancel (pow_ne_zero _ (by norm_num)) (by finiteness),mul_one] at hl
    exact ⟨n,hl⟩
  have hu := Nat.find_spec hh
  generalize he : Nat.find hh = k at hu
  cases k with
  | zero => simp [h.not_ge] at hu
  | succ n =>
    refine ⟨n,lt_of_not_ge (Nat.find_min hh (show n < Nat.find hh by omega)),?_⟩
    rw [pow_succ] at hu
    exact hu.trans_eq (by ac_rfl)

theorem schWeak_low_band {x y : ℝ≥0∞} (hx : x ≠ ∞) (hy : 0 < y) (h : y ≤ x) :
    ∃ n : ℕ, x * (2⁻¹:ℝ≥0∞)^(n+1) < y ∧ y ≤ 2 * (x * (2⁻¹:ℝ≥0∞)^(n+1)) := by
  have hh := schWeak_small hx hy
  have hu := Nat.find_spec hh
  generalize he : Nat.find hh = k at hu
  cases k with
  | zero => simp [h.not_gt] at hu
  | succ n =>
    refine ⟨n,hu,?_⟩
    have hl := le_of_not_gt (Nat.find_min hh (show n < Nat.find hh by omega))
    refine hl.trans_eq ?_
    rw [pow_succ]
    calc
      _ = x * (2⁻¹:ℝ≥0∞)^n * (2 * 2⁻¹) := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]
      _ = _ := by ac_rfl

end
end PolydiscLean


