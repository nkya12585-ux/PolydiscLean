import PolydiscLean.DiscSelection
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

theorem disc_bad_upper {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {S : Set X} (hs : MeasurableSet S)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, f x ≤ g x + b) (h' : ∀ x ∉ S, f x ≤ g x + a) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ) + a + μ.real S * b := by
  have hi : Integrable (S.indicator (fun _ => b)) μ := (integrable_const _).indicator hs
  refine le_trans (integral_mono hf ((hg.add (integrable_const a)).add hi) ?_) ?_
  · intro x
    change f x ≤ g x + a + S.indicator (fun _ => b) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      linarith [h x]
    · rw [indicator_of_notMem hx,add_zero]
      exact h' x hx
  · simp only [Pi.add_apply]
    rw [integral_add (f := fun x => g x + a) (hg.add (integrable_const a)) hi,integral_add hg (integrable_const a),
      integral_indicator hs,setIntegral_const]
    simp [smul_eq_mul]

theorem discMean_bound {C : ℝ} {f : Circle1 → ℝ} (hf : Continuous f)
    (h : ∀ x, ‖f x‖ ≤ C) : ‖∫ x, f x ∂haar1‖ ≤ C := by
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (integral_mono (compact_integrable hf).norm (integrable_const C) h).trans_eq (by simp)

end
end PolydiscLean


