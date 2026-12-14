import PolydiscLean.Area
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean

theorem cone_measurable (c : ℝ) (t : Circle1) : MeasurableSet (cone c t) :=
  ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm
      (continuous_const.mul (continuous_const.sub continuous_norm)))).measurableSet

theorem radial_le_deriv (g : ℂ → ℂ) {p : ℝ} (hp : 0 < p) (c : ℝ) :
    areaPower p (cone c) (radial g) ≤ areaPower p (cone c) (deriv g) := by
  apply lintegral_mono
  intro t
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply setLIntegral_mono' (cone_measurable c t)
  intro z hz
  apply pow_le_pow_left₀ (by simp)
  rw [← ofReal_norm, ← ofReal_norm, radial, norm_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (show ‖z‖ < 1 from hz.1).le)

theorem outer_deriv (g : ℂ → ℂ) (z : ℂ) (hz : 1/2 ≤ ‖z‖) :
    ‖deriv g z‖ₑ ^ 2 ≤ 4 * ‖radial g z‖ₑ ^ 2 := by
  have h : ‖deriv g z‖ₑ ≤ 2 * ‖radial g z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, radial, norm_mul]
    have e := ENNReal.ofReal_le_ofReal (show ‖deriv g z‖ ≤ 2 * (‖z‖ * ‖deriv g z‖) by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (norm_nonneg (deriv g z))])
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at e
    exact e
  apply (pow_le_pow_left₀ (by simp) h 2).trans
  rw [mul_pow]
  norm_num

theorem hardy_le_area (p c : ℝ) (hp : 0 < p) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g unitDisc → g 0 = 0 →
    hardyPower p g ≤ ENNReal.ofReal C * areaPower p (cone c) (deriv g) := by
  obtain ⟨C,hC,h⟩ := radial_cone p c hp hc
  exact ⟨C,hC,fun g hg h0 => (h g hg h0).1.trans
    (mul_le_mul' le_rfl (radial_le_deriv g hp c))⟩
end PolydiscLean
