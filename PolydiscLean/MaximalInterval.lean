import PolydiscLean.External
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean

theorem interval_centered_bound {f : ℝ → ℂ} {x l u r : ℝ}
    (hr : 0 < r) (hl : x-r ≤ l) (hu : u ≤ x+r) :
    (ENNReal.ofReal (2*r))⁻¹ * (∫⁻ y in Set.Ioo l u, ‖f y‖ₑ ∂volume) ≤ centeredMax f x :=
  (mul_le_mul' le_rfl (lintegral_mono'
    (Measure.restrict_mono (Set.Ioo_subset_Ioo hl hu) le_rfl) le_rfl)).trans
    (le_iSup (fun r : Set.Ioi (0:ℝ) => (ENNReal.ofReal (2*r.val))⁻¹ *
      ∫⁻ y in Set.Ioo (x-r.val) (x+r.val), ‖f y‖ₑ ∂volume) ⟨r,hr⟩)

/-- A lifted arc of length t lies in a centered interval of radius c*t
as seen from any point of the concentric arc of length c*t. -/
theorem enlarged_lift_bound (f : ℝ → ℂ) {x a t c : ℝ}
    (ht : 0 < t) (hc : 1 ≤ c) (hx : |x-a| ≤ c*t/2) :
    (ENNReal.ofReal (2*c*t))⁻¹ *
      (∫⁻ y in Set.Ioo (a-t/2) (a+t/2), ‖f y‖ₑ ∂volume) ≤ centeredMax f x := by
  rw [mul_assoc]
  obtain ⟨l,r⟩ := abs_le.mp hx
  have h := mul_nonneg (sub_nonneg.mpr hc) ht.le
  exact interval_centered_bound (by positivity) (by linarith) (by linarith)
end PolydiscLean
