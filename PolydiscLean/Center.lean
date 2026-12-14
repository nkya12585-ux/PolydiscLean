import PolydiscLean.AreaReverse
import Mathlib.Analysis.Calculus.Deriv.Add
open MeasureTheory Metric
open scoped ENNReal
namespace PolydiscLean

theorem center_value {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDisc) :
    ‖g 0‖ₑ ^ p ≤ (2:ℝ≥0∞)^p * hardyPower p g := by
  by_cases he : g 0 = 0
  · simp [he,ENNReal.zero_rpow_of_pos hp]
  have h0 := norm_pos_iff.mpr he
  have h := hg.continuousOn.continuousAt ((show IsOpen unitDisc from
    isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖(0:ℂ)‖ < 1 by simp))
  obtain ⟨δ,hδ,e⟩ := Metric.continuousAt_iff.mp h (‖g 0‖/2) (by positivity)
  let r : Set.Ioo (0:ℝ) 1 := ⟨min δ 1 / 2,by constructor <;> grind⟩
  have hr : r.val < δ := by change min δ 1 / 2 < δ; grind
  apply le_trans _ (mul_le_mul' le_rfl (le_iSup (fun r : Set.Ioo (0:ℝ) 1 =>
    ∫⁻ t, ‖g ((r.val : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1) r))
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  have eq : ‖g 0‖ₑ ^ p = ∫⁻ _ : Circle1, ‖g 0‖ₑ ^ p ∂haar1 := by simp
  rw [eq]
  apply lintegral_mono
  intro t
  have l := e (x := (r.val : ℂ)*boundaryPoint t) (by
    rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos r.property.1,show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,mul_one]
    exact hr)
  rw [dist_eq_norm,norm_sub_rev] at l
  have b : ‖g 0‖ ≤ 2 * ‖g ((r.val : ℂ)*boundaryPoint t)‖ := by
    linarith [norm_sub_norm_le (g 0) (g ((r.val : ℂ)*boundaryPoint t))]
  have q := ENNReal.ofReal_le_ofReal b
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ofReal_norm,ofReal_norm] at q
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp.le] using ENNReal.rpow_le_rpow q hp.le

theorem hardy_add_const {p : ℝ} (hp : 0 < p) (g : ℂ → ℂ) (b : ℂ) :
    hardyPower p (fun z => g z + b) ≤ (2:ℝ≥0∞)^p * (hardyPower p g + ‖b‖ₑ ^ p) := by
  apply iSup_le
  intro r
  have a : (∫⁻ t, ‖g ((r.val : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1) ≤ hardyPower p g :=
    le_iSup (fun r : Set.Ioo (0:ℝ) 1 => ∫⁻ t, ‖g ((r.val : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1) r
  refine le_trans ?_ (mul_le_mul' le_rfl (add_le_add a le_rfl))
  have e : ‖b‖ₑ ^ p = ∫⁻ _ : Circle1, ‖b‖ₑ ^ p ∂haar1 := by simp
  conv_rhs => rw [e,← lintegral_add_right _ measurable_const,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro t
  exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) hp.le).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)
end PolydiscLean
