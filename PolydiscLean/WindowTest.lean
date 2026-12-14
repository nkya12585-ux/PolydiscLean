import PolydiscLean.DyadicCells
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {X : Type*} [MeasurableSpace X]
def testPower {N : ℕ} (p : ℝ) (μ : Measure X) (W : Fin N → Set X) (h : Fin N → X → ℂ) :=
  ∫⁻ x, (∑ i, (W i).indicator (fun x => ‖h i x‖ₑ ^ 2) x) ^ (p/2) ∂μ

theorem testPower_two {N : ℕ} (μ : Measure X) (W : Fin N → Set X) (h : Fin N → X → ℂ)
    (hW : ∀ i, MeasurableSet (W i)) (hm : ∀ i, Measurable (h i)) :
    testPower 2 μ W h = ∑ i, ∫⁻ x in W i, ‖h i x‖ₑ ^ 2 ∂μ := by
  unfold testPower
  norm_num
  rw [lintegral_finsetSum _ (fun i _ => ((hm i).eNorm.pow_const 2).indicator (hW i))]
  exact sum_congr rfl (fun i _ => lintegral_indicator (hW i) _)

theorem testPower_two_bound {N : ℕ} (μ ν : Measure X) (W : Fin N → Set X) (h : Fin N → X → ℂ)
    (hW : ∀ i, MeasurableSet (W i)) (hm : ∀ i, Measurable (h i)) (C : ℝ≥0∞)
    (ht : ∀ i, (∫⁻ x in W i, ‖h i x‖ₑ ^ 2 ∂μ) ≤ C * ∫⁻ x in W i, ‖h i x‖ₑ ^ 2 ∂ν) :
    testPower 2 μ W h ≤ C * testPower 2 ν W h := by
  rw [testPower_two μ W h hW hm,testPower_two ν W h hW hm,mul_sum]
  exact sum_le_sum (fun i _ => ht i)
end
end PolydiscLean
