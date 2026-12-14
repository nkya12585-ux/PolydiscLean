import PolydiscLean.ConnectedRatio
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def productPoisson (f : Torus 2 → ℝ) (w : DiscPoint) :=
  ∫ x, f x * schPoisson w x ∂torusMeasure 2

def PoissonUnbounded (μ : Measure DiscPoint) :=
  ∀ B : ℝ, 0 < B → ∃ f : Torus 2 → ℝ, MemLp f 2 (torusMeasure 2) ∧
    ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂torusMeasure 2) <
      ∫⁻ w, ‖productPoisson f w‖ₑ ^ (2:ℝ) ∂μ

theorem productPoisson_indicator {Ω : Set (Torus 2)} (ho : MeasurableSet Ω) (w : DiscPoint) :
    productPoisson (packIndicator Ω) w = ∫ x in Ω, schPoisson w x ∂torusMeasure 2 := by
  rw [productPoisson,← integral_indicator ho]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ω <;> simp [packIndicator,hx]

theorem StrictBlowup.poisson {μ : Measure DiscPoint} [IsFiniteMeasure μ]
    (h : StrictBlowup μ) (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2) : PoissonUnbounded μ := by
  intro B hb
  let c : ℝ := ((1/50:ℝ)^2)^2
  have hc : 0 < c := by unfold c; norm_num
  obtain ⟨U,ho,_,_,_,hm⟩ := h 1 (B/c) zero_lt_one (div_pos hb hc)
  let Ω := torusLift U
  have hu : MeasurableSet Ω := (torusLift_open ho).measurableSet
  let f := packIndicator Ω
  refine ⟨f,(memLp_const (1:ℝ)).indicator hu.nullMeasurableSet,?_⟩
  have he : (∫⁻ x, ‖f x‖ₑ ^ (2:ℝ) ∂torusMeasure 2) = haar2 U := by
    have he' (x) : ‖f x‖ₑ ^ (2:ℝ) = Ω.indicator (fun _ => (1:ℝ≥0∞)) x := by
      by_cases hx : x ∈ Ω <;> simp [f,packIndicator,hx,ENNReal.rpow_two]
    simp_rw [he']
    rw [lintegral_indicator hu,setLIntegral_const,one_mul,torusLift_mass ho.measurableSet]
  rw [he]
  have hlt : B * haar2.real U < c * μ.real (strictTent U) := by
    rw [div_mul_eq_mul_div] at hm
    rw [mul_comm c]
    exact (div_lt_iff₀ hc).mp hm
  have hl : ENNReal.ofReal B * haar2 U < ENNReal.ofReal c * μ (strictTent U) := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff (by
      linarith [mul_nonneg hb.le (measureReal_nonneg (μ := haar2) (s := U))] :
      0 < c * μ.real (strictTent U))).mpr hlt
    simpa only [ENNReal.ofReal_mul hb.le,ENNReal.ofReal_mul hc.le,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
  refine hl.trans_le ?_
  rw [← setLIntegral_const]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  filter_upwards [ae_restrict_mem (strictTent_open U).measurableSet,
    ae_restrict_of_ae hs] with w hw hw'
  have hh := openTent_mass hw' (strictTent_subset (U := U) Subset.rfl hw)
  rw [ENNReal.rpow_two,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold f c
  rw [productPoisson_indicator hu,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (hh.trans (le_abs_self _)) _

end
end PolydiscLean

