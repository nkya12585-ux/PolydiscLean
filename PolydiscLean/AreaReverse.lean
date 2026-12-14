import PolydiscLean.InnerIntegral
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
theorem quarter_deriv (g : ℂ → ℂ) (z : ℂ) (hz : 1/4 ≤ ‖z‖) :
    ‖deriv g z‖ₑ ^ 2 ≤ 16 * ‖radial g z‖ₑ ^ 2 := by
  have h : ‖deriv g z‖ₑ ≤ 4 * ‖radial g z‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, radial, norm_mul]
    have e := ENNReal.ofReal_le_ofReal (show ‖deriv g z‖ ≤ 4 * (‖z‖ * ‖deriv g z‖) by
      nlinarith [mul_nonneg (sub_nonneg.mpr hz) (norm_nonneg (deriv g z))])
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at e
    exact e
  apply (pow_le_pow_left₀ (by simp) h 2).trans
  rw [mul_pow]
  norm_num


theorem cone_energy {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDisc)
    (t : Circle1) {c : ℝ} (hc : 7 ≤ c) :
    (∫⁻ z in cone c t, ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ≤
      32 * ∫⁻ z in cone c t, ‖radial g z‖ₑ ^ 2 ∂areaMeasure := by
  let U := cone c t \ small
  have ms : MeasurableSet small := (isOpen_lt continuous_norm continuous_const).measurableSet
  have sub : cone c t ⊆ small ∪ U := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun h => ⟨hz,h⟩
  have e : (∫⁻ z in U, ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ≤
      16 * ∫⁻ z in cone c t, ‖radial g z‖ₑ ^ 2 ∂areaMeasure := by
    rw [← lintegral_const_mul' _ _ (by finiteness)]
    refine (setLIntegral_mono' ((cone_measurable c t).diff ms)
      (fun z hz => quarter_deriv g z (le_of_not_gt hz.2))).trans ?_
    exact lintegral_mono' (Measure.restrict_mono Set.diff_subset le_rfl) le_rfl
  have q := (inner_energy hg t hc).trans e
  refine (lintegral_mono' (Measure.restrict_mono sub le_rfl) le_rfl).trans
    ((lintegral_union_le _ small U).trans ((add_le_add q e).trans ?_))
  rw [← add_mul]
  norm_num

theorem reverse_power {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g unitDisc) :
    areaPower p (cone c) (deriv g) ≤ (32:ℝ≥0∞) ^ (p/2) * areaPower p (cone c) (radial g) := by
  unfold areaPower
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro t
  have h := ENNReal.rpow_le_rpow (cone_energy hg t hc) (show 0 ≤ p/2 by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at h
  exact h
end PolydiscLean
