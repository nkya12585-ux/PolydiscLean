import PolydiscLean.TrigLimit
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem OrientedBound.indicator {p : ℝ} {μ : Measure DiscPoint} {C : ℝ≥0∞}
    (h : OrientedBound μ p C) (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    (hp : 2 ≤ p) {k : ℕ} (hk : p ≤ (↑(2*(k+1) : ℕ) : ℝ))
    {U : Set Torus2} (hu : IsOpen U) (hne : Uᶜ.Nonempty) (hm : 0 < haar2.real U) :
    trigOutput μ p (U.indicator (fun _ => (1:ℂ))) ≤
      projBound p k (projBound p k C) * ENNReal.ofReal (3 * haar2.real U) := by
  obtain ⟨f,hf,hb,ht⟩ := trigBand_indicator hu hne
  have hc (n) := (hf n).cont
  refine (trigOutput_limit hc hb ht hs p).trans ?_
  have hlim := (evenMass_limit hc hb ht hu 0).add (evenMass_limit hc hb ht hu k)
  have hx : ∀ᶠ n in atTop, mixMass k (f n) < 3 * haar2.real U :=
    hlim.eventually (Iio_mem_nhds (by linarith))
  refine liminf_le_of_le (by isBoundedDefault) fun b hh => ?_
  obtain ⟨n,hn,hn'⟩ := (hh.and hx).exists
  exact hn.trans ((h.full hs hp hk (hf n)).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hn'.le)))

theorem trigIndicator_eq {U : Set Torus2} (hu : IsOpen U) (w : DiscPoint) :
    trigPoisson (U.indicator (fun _ => (1:ℂ))) w =
      ((∫ x in torusLift U, schPoisson w x ∂torusMeasure 2 : ℝ) : ℂ) := by
  have hm : MeasurePreserving MeasurableEquiv.finTwoArrow (torusMeasure 2) haar2 :=
    measurePreserving_finTwoArrow haar1
  rw [trigPoisson,← hm.integral_comp',← integral_indicator (torusLift_open hu).measurableSet,
    ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  change (productKernel w (x 0,x 1) : ℂ) * U.indicator _ (x 0,x 1) = _
  rw [← productKernel_eq w x]
  by_cases hx : (x 0,x 1) ∈ U
  · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ torusLift U from hx),mul_one]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x ∉ torusLift U from hx),mul_zero,
      Complex.ofReal_zero]

theorem trigIndicator_lower {p : ℝ} {μ : Measure DiscPoint} (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    (hp : 2 ≤ p) {U : Set Torus2} (hu : IsOpen U) :
    ENNReal.ofReal ((1/50:ℝ)^2) ^ p * μ (strictTent U) ≤
      trigOutput μ p (U.indicator (fun _ => (1:ℂ))) := by
  rw [← setLIntegral_const]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  filter_upwards [ae_restrict_mem (strictTent_open U).measurableSet,ae_restrict_of_ae hs]
    with w hw hw'
  have hh := openTent_mass hw' (strictTent_subset (U := U) Subset.rfl hw)
  rw [trigIndicator_eq hu,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hh.trans (le_abs_self _))) (by linarith)

end
end PolydiscLean


