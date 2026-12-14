import PolydiscLean.OriginWindowBound
import PolydiscLean.TheoremAllExtension
import PolydiscLean.CollarLimits

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean
noncomputable section

def analyticCompBounds {m d : ℕ} (p : ℝ) (Φ : (Fin m → ℂ) → Fin d → ℂ) :=
  {C : ℝ≥0∞ | C ≠ ∞ ∧ ∀ f : (Fin d → ℂ) → ℂ, AnalyticOnNhd ℂ f (polydisc d) →
    polyHardy p (f ∘ Φ) ≤ C * polyHardy p f}

def analyticCompPower {m d : ℕ} (p : ℝ) (Φ : (Fin m → ℂ) → Fin d → ℂ) : ℝ≥0∞ :=
  ⨅ C : analyticCompBounds p Φ, C.val

theorem analyticCompPower_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p 1
    (A ≠ ∞ → K * A ∈ analyticCompBounds p Φ) ∧
    analyticCompPower p Φ ≤ K * A ∧ A ≤ L * analyticCompPower p Φ := by
  obtain ⟨K,hK,hup⟩ := polynomial_comp_uniform_of_A1 (d := d) hp
  obtain ⟨L,hL,hlo⟩ := necessity_bounded_of_poly_measure (d := d) hp
  have hK' : K + 1 ≠ ∞ := by finiteness
  have hL' : L + 1 ≠ ∞ := by finiteness
  refine ⟨K+1,L+1,hK',hL',?_⟩
  intro m Φ hd hΦ W σ hσ ht A
  let μ := (torusMeasure m).map W
  obtain ⟨hprob,hμ,hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  have hu (ha : A ≠ ∞) : (K+1)*A ∈ analyticCompBounds p Φ := by
    refine ⟨ENNReal.mul_ne_top hK' ha, fun f hf => ?_⟩
    have h := polyHardy_comp_le_of_analytic hp hd.continuousOn hΦ
      (ENNReal.mul_ne_top hK ha) (hup hd hΦ hσ ht hμ ha) hf
    exact h.trans (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
  refine ⟨hu, ?_, ?_⟩
  · by_cases ha : A = ∞
    · rw [ha, ENNReal.mul_top (by positivity : K + 1 ≠ 0)]
      exact le_top
    · exact iInf_le (fun C : analyticCompBounds p Φ => C.val) ⟨_,hu ha⟩
  · unfold analyticCompPower
    rw [ENNReal.mul_iInf_of_ne (by positivity) hL']
    refine le_iInf fun C => ?_
    apply le_trans (b := L * C.val) _ (mul_le_mul' le_self_add le_rfl)
    refine @hlo μ hfinite hμ C.val C.property.1 (fun Q => ?_)
    let f : (Fin (d + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w Q
    have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval Q
    change (∫⁻ w, ‖f w‖ₑ ^ p ∂μ) ≤ C.val * polyHardy p f
    rw [← hpush p hp f hf.continuous hf.differentiableOn]
    exact C.property.2 f ((analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _))

theorem analyticCompPower_criterion {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∃ (σ : ℕ → ℕ) (W : Torus m → Fin (d + 1) → ℂ), StrictMono σ ∧
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) ∧
    let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p
    let a := ⨅ s : Ioi (0 : ℝ), A s.val
    Tendsto A (𝓝[>] 0) (𝓝 a) ∧
    ((analyticCompBounds p Φ).Nonempty ↔ A 1 ≠ ∞) ∧
    (analyticCompPower p Φ ≠ ∞ ↔ A 1 ≠ ∞) ∧ (A 1 ≠ ∞ ↔ a ≠ ∞) ∧
    (AnalyticHardyCompact m (d + 1) p Φ ↔ a = 0) ∧
    analyticCompPower p Φ ^ (1/p) ≤ K * A 1 ^ (1/p) ∧
    A 1 ^ (1/p) ≤ L * analyticCompPower p Φ ^ (1/p) := by
  obtain ⟨K,L,hK,hL,h⟩ := analyticCompPower_uniform (d := d) hp
  have hr : 0 ≤ 1 / p := by positivity
  refine ⟨K^(1/p),L^(1/p),ENNReal.rpow_ne_top_of_nonneg hr hK,
    ENNReal.rpow_ne_top_of_nonneg hr hL,?_⟩
  intro m Φ hd hΦ
  obtain ⟨σ,W,hσ,ht⟩ := polydisc_radial_ae_subsequence hd hΦ
  refine ⟨σ,W,hσ,ht,?_⟩
  intro A a
  obtain ⟨_,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ.tendsto_atTop ht
  have ha := oneCoordinate_test_tendsto_zero_right _ hp.le hμ
  obtain ⟨_,hu,hl⟩ := h hd hΦ hσ.tendsto_atTop ht
  refine ⟨ha, (oneCoordinate_analytic_bounded_iff hp hd hΦ hσ.tendsto_atTop ht).1.symm,
    ⟨fun hc => ne_top_of_le_ne_top (ENNReal.mul_ne_top hL hc) hl,
     fun hc => ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hc) hu⟩,
    oneCoordinate_test_right_limit_finite_iff hp hd hΦ hσ.tendsto_atTop ht, ?_, ?_, ?_⟩
  · rw [oneCoordinate_analytic_compact_iff hp hd hΦ hσ.tendsto_atTop ht]
    exact ⟨fun hz => tendsto_nhds_unique ha hz, fun he => he ▸ (show Tendsto A (𝓝[>] 0) (𝓝 a) from ha)⟩
  · rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact ENNReal.rpow_le_rpow hu hr
  · rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact ENNReal.rpow_le_rpow hl hr

end
end PolydiscLean
