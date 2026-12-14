import PolydiscLean.IntegratedSigns
open MeasureTheory
open scoped ENNReal
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem randomize (μ : Measure α) (ν : Measure β) (p : ℝ) (hp : 0 < p)
    (n : ℕ) (hn : p/2 ≤ n) (K : ℝ≥0∞) (X : α → ι → E) (Y : β → ι → F)
    (hX : ∀ s, AEMeasurable (fun t => ‖walk (X t) s‖ₑ ^ p) μ)
    (hY : ∀ s, AEMeasurable (fun t => ‖walk (Y t) s‖ₑ ^ p) ν)
    (hT : ∀ s, signPower ν p Y s ≤ K * signPower μ p X s) :
    vectorPower ν p Y ≤ khLow p * khHigh n * K * vectorPower μ p X := by
  let N : ℝ≥0∞ := Fintype.card (ι → Bool)
  have hnz : N ≠ 0 := by unfold N; positivity
  have hfin : N ≠ ∞ := by unfold N; finiteness
  have h := (kh_integral ν p hp n hn Y hY).1
  have e := sum_le_sum (s := univ) (fun s _ => hT s)
  rw [← mul_sum] at e
  have r := (kh_integral μ p hp n hn X hX).2
  have a : N * vectorPower ν p Y ≤ N * (khLow p * khHigh n * K * vectorPower μ p X) := by
    apply (h.trans (mul_le_mul' le_rfl (e.trans (mul_le_mul' le_rfl r)))).trans
    unfold N
    exact le_of_eq (by ac_rfl)
  have q := mul_le_mul' (le_refl N⁻¹) a
  rwa [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hnz hfin,one_mul,one_mul] at q
end
end PolydiscLean
