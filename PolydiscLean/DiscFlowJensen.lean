import PolydiscLean.DiscPathJensen
open MeasureTheory Set Filter Finset
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

def expectation (a : DiscPoint) (i k : ℕ) (g : DiscPoint → ℝ) :=
  ∫ z, D.law a i k z * g (D.H.position D.B K i D.t k z) ∂haar2

variable {a : DiscPoint} (ha : ∀ j, ‖a j‖ ≤ 1/4) {ρ : ℝ} (hr : D.RadiusBound ρ)
  {g : DiscPoint → ℝ} (hg : Continuous g) (h : DiscJensen ρ g)
include ha hr hg h

theorem expectation_zero {i : ℕ} (hi : i < 2^K) : g a ≤ D.expectation a i 0 g := by
  have h₁ := D.lower i 0
  have h₂ := D.lower (2^K-1-i) 0
  have h₃ := hr i hi 0 (Nat.zero_le K)
  have h₄ := hr (2^K-1-i) (by omega) 0 (Nat.zero_le K)
  exact h.start (a := a) hg (by linarith) (by linarith) h₃ h₄
    ((D.param_small (ha 0) i).trans_lt (by norm_num))
    ((D.param_small (ha 1) (2^K-1-i)).trans_lt (by norm_num)) (by linarith [ha 1])

set_option maxHeartbeats 800000 in
theorem expectation_step {i k : ℕ} (hi : i < 2^K) (hk : k < K) :
    D.expectation a i k g ≤ D.expectation a i (k+1) g := by
  let f := fun z => g (D.H.position D.B K i D.t (k+1) z)
  have hf : Continuous f := hg.comp (D.H.position_continuous _ _ _ _ _)
  have hu := D.law_cont ha i k
  have hm := path_pos D.hb K i k
  have hn := path_pos D.hb K (2^K-1-i) k
  have he : D.expectation a i (k+1) g = _ := D.H.stepTerm_mean D.P hm hn hu hf
  rw [he]
  have hl : Integrable (fun z => D.law a i k z * g (D.H.position D.B K i D.t k z)) haar2 :=
    compact_integrable (hu.mul (hg.comp (D.H.position_continuous _ _ _ _ _)))
  refine integral_mono hl (D.H.stepTerm_integrable D.P _ _ hu hf).integral_prod_left ?_
  intro z
  exact D.H.stepTerm_bound D.P hu hf (D.law_nonneg ha i k) z _ (D.path_jensen hr h hi hk z)

theorem mean_jensen : g a ≤ D.mean a g := by
  have hh (i : ℕ) (hi : i < 2^K) (k : ℕ) (hk : k ≤ K) : g a ≤ D.expectation a i k g := by
    induction k with
    | zero => exact D.expectation_zero ha hr hg h hi
    | succ k ih => exact (ih (by omega)).trans (D.expectation_step ha hr hg h hi hk)
  have he : (2:ℝ)⁻¹^K * ∑ _i ∈ range (2^K), g a = g a := by
    rw [sum_const,card_range,nsmul_eq_mul,← mul_assoc]
    push_cast
    rw [← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]
  refine he.ge.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity))
  have hu := hh i (mem_range.mp hi) K le_rfl
  rwa [expectation,PhaseData.last_position] at hu

end DiscProcess
end
end PolydiscLean
