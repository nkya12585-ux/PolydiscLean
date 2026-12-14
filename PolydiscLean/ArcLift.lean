import PolydiscLean.PeriodicMaximal
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable def circleArc (a t : ℝ) : Set Circle1 :=
  ((↑) : ℝ → Circle1) '' Ioo (a-t/2) (a+t/2)

theorem lifted_arc_bound (f : Circle1 → ℂ) {a x t c r : ℝ}
    (ht : 0 < t) (hc : 1 ≤ c) (hx : x ∈ Ioc (0:ℝ) 1)
    (hr : r = min (c*t) 1) (ht1 : t ≤ 1) (hxr : |x-a| ≤ r/2)
    (A : ℝ≥0∞) (hA : ∀ u ∈ circleArc a t, A ≤ ‖f u‖ₑ) :
    A ≤ (ENNReal.ofReal (2*c)) * centeredMax (cutLift f) x := by
  have hr1 : r ≤ 1 := hr ▸ min_le_right _ _
  have hrct : r ≤ c*t := hr ▸ min_le_left _ _
  have hxc : |x-a| ≤ c*t/2 := hxr.trans (by linarith)
  have hct : 0 < c*t := by positivity
  obtain ⟨l,u⟩ := abs_le.mp hxr
  have inside : Ioo (a-t/2) (a+t/2) ⊆ Ioc (-1:ℝ) 2 := by
    intro y hy
    exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  have hI : A * ENNReal.ofReal t ≤
      ∫⁻ y in Ioo (a-t/2) (a+t/2), ‖cutLift f y‖ₑ ∂volume := by
    have q := setLIntegral_mono' (μ := (volume : Measure ℝ)) measurableSet_Ioo
      (fun y hy => (show A ≤ ‖cutLift f y‖ₑ from by
        rw [cutLift,indicator_of_mem (inside hy)]
        exact hA _ ⟨y,hy,rfl⟩))
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
      show a+t/2-(a-t/2)=t by ring] at q
    exact q
  have h := (mul_le_mul' le_rfl hI).trans
    (enlarged_lift_bound (cutLift f) ht hc hxc)
  have ht0 : ENNReal.ofReal t ≠ 0 := by positivity
  have hc0 : ENNReal.ofReal (2*c) ≠ 0 := by positivity
  rw [show 2*c*t = (2*c)*t from rfl, ENNReal.ofReal_mul (by positivity),ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)] at h
  have e : (ENNReal.ofReal (2*c) * ((ENNReal.ofReal (2*c))⁻¹ * (ENNReal.ofReal t)⁻¹ * (A * ENNReal.ofReal t))) = A := by
    calc
      _ = ((ENNReal.ofReal (2*c) * (ENNReal.ofReal (2*c))⁻¹) *
          (ENNReal.ofReal t * (ENNReal.ofReal t)⁻¹)) * A := by ac_rfl
      _ = A := by rw [ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top,
        ENNReal.mul_inv_cancel ht0 ENNReal.ofReal_ne_top,one_mul,one_mul]
  exact e ▸ mul_le_mul' (le_refl (ENNReal.ofReal (2*c))) h
end PolydiscLean
