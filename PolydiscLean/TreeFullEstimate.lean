import PolydiscLean.TreeDiscard
open Finset MeasureTheory
namespace PolydiscLean
noncomputable section

theorem tree_cutoff_exists {t : ℝ} (ht : 0 < t) (K : ℕ) :
    ∃ L : ℕ, (2 : ℝ)^K * Real.exp (-t * L)^2 ≤ 1 := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-t)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have h : Filter.Tendsto (fun n : ℕ => (2 : ℝ)^K * (Real.exp (-t)^n)^2)
      Filter.atTop (nhds 0) := by
    simpa using (he.pow 2).const_mul ((2 : ℝ)^K)
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h).2 1 zero_lt_one).exists
  refine ⟨n,?_⟩
  rw [mul_comm (-t),Real.exp_nat_mul]
  exact hn.le

set_option maxHeartbeats 900000 in
theorem tree_full_estimate {B D K L : ℕ} (hB : 2 * D + 2 ≤ B) (hBL : 4 * L < B)
    {t : ℝ} (ht : 0 < t) (hL : (2 : ℝ)^K * Real.exp (-t * L)^2 ≤ 1)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ))
    (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (2 : ℝ)⁻¹ ^ K * ∑ i ∈ range (2 ^ K),
      ∫ z, ‖weight B K i c z‖ *
        ‖poly (U.map treeIndex) (treeCoeff B K t i f) z‖ ^ 2 ∂haar2 ≤
      2 * (fourierConstant + 1) * ∑ u ∈ U, ‖f u‖ ^ 2 := by
  have hb : 0 < B := by omega
  let A := ∑ u ∈ U, ‖f u‖ ^ 2
  let E := fun (i : ℕ) (S : Finset Index2) =>
    ∫ z, ‖weight B K i c z‖ * ‖poly S (treeCoeff B K t i f) z‖ ^ 2 ∂haar2
  let H := fun i => (U.map treeIndex).filter fun u => u ∈ freqWindow B L K i
  let T := fun i => (U.map treeIndex).filter fun u => u ∉ freqWindow B L K i
  have hmain : (2 : ℝ)⁻¹ ^ K * ∑ i ∈ range (2 ^ K), E i (H i) ≤ fourierConstant * A := by
    unfold H
    simp_rw [treeWindow_eq]
    exact fourier_estimate hB hBL c hc hF U f (treeDamping B K t)
      (fun i u => (treeDamping_bounds hb ht K i u).1)
  have hsplit (i : ℕ) : E i (U.map treeIndex) ≤ 2 * (E i (H i) + A) := by
    have he (z : Torus2) : poly (U.map treeIndex) (treeCoeff B K t i f) z =
        poly (H i) (treeCoeff B K t i f) z + poly (T i) (treeCoeff B K t i f) z := by
      unfold poly H T
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    refine le_trans (b := 2 * (E i (H i) + E i (T i))) ?_
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (tree_discard hb ht hL i c hF U f)) (by norm_num))
    unfold E
    simp_rw [he]
    exact energy_add (weight B K i c) _ _ (cont_variable B K i (fun _ => c))
      (cont_poly _ _) (cont_poly _ _)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsplit i)
    (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ K)) ?_
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  push_cast
  have hid : (2 : ℝ)⁻¹ ^ K * 2 ^ K = 1 := by rw [← mul_pow]; norm_num
  change _ ≤ 2 * (fourierConstant + 1) * A
  rw [mul_left_comm, mul_add ((2 : ℝ)⁻¹ ^ K), ← mul_assoc ((2 : ℝ)⁻¹ ^ K) (2 ^ K),hid]
  linarith

end
end PolydiscLean
