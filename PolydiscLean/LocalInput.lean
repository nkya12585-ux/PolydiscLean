import PolydiscLean.CellOverlap
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean

theorem local_input_energy {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (D : ι → Set α) (U : Set α) (M : ℕ)
    (hD : ∀ i ∈ s, MeasurableSet (D i)) (hU : MeasurableSet U)
    (hsub : ∀ i ∈ s, D i ⊆ U)
    [∀ z i, Decidable (z ∈ D i)]
    (hm : ∀ z, (s.filter (fun i => z ∈ D i)).card ≤ M)
    {F : α → ℝ≥0∞} (hf : Measurable F) :
    (∑ i ∈ s, ∫⁻ z in D i, F z ∂μ) ≤ M * ∫⁻ z in U, F z ∂μ := by
  classical
  have eq (i) (hi : i ∈ s) : (∫⁻ z in D i, F z ∂μ) = ∫⁻ z, (D i).indicator F z ∂μ :=
    (lintegral_indicator (μ := μ) (hD i hi) F).symm
  rw [sum_congr rfl eq,← lintegral_finsetSum _ (fun i hi => hf.indicator (hD i hi)),
    ← lintegral_indicator hU,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro z
  change (∑ i ∈ s, (D i).indicator F z) ≤ (M:ℝ≥0∞) * U.indicator F z
  by_cases hz : z ∈ U
  · rw [Set.indicator_of_mem hz]
    have h : ∑ i ∈ s, (D i).indicator F z = ∑ _i ∈ s.filter (fun i => z ∈ D i), F z := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : z ∈ D i <;> simp [hi]
    rw [h,sum_const,nsmul_eq_mul]
    exact mul_le_mul' (by exact_mod_cast hm z) le_rfl
  · rw [Set.indicator_of_notMem hz,mul_zero]
    rw [sum_eq_zero]
    intro i hi
    exact Set.indicator_of_notMem (fun h => hz (hsub i hi h)) _
end PolydiscLean
