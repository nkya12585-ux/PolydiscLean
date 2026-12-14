import PolydiscLean.SmallTestCollar
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {m d : ℕ} {p : ℝ} {Φ : (Fin m → ℂ) → Fin (d+1) → ℂ}
    {W : Torus m → Fin (d+1) → ℂ} {σ : ℕ → ℕ}
    (hp : 0 < p) (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d+1)))
    (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
include hp hd hΦ hσ ht

set_option maxHeartbeats 1500000 in
theorem analytic_bounded_collar_iff :
    (analyticCompBounds p Φ).Nonempty ↔ polynomialCollarPower ((torusMeasure m).map W) p (-1) ≠ ∞ := by
  let μ := (torusMeasure m).map W
  obtain ⟨hprob,hμ,hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  rw [← show oneCoordinateTestPowerConstantTotal μ p 1 ≠ ∞ ↔ (analyticCompBounds p Φ).Nonempty
    from (oneCoordinate_analytic_bounded_iff hp hd hΦ hσ ht).1,
    (oneCoordinate_polynomial_bounded_iff hp hd hΦ hσ ht).1]
  have he (Q : MvPolynomial (Fin (d+1)) ℂ) :
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) = ∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ :=
    hpush p hp (fun w => MvPolynomial.eval w Q) (mvPoly_eval_continuous Q) (differentiable_mvPolynomial_eval Q).differentiableOn
  simp_rw [he]
  constructor
  · rintro ⟨C,hC,h⟩
    exact ne_top_of_le_ne_top hC (polynomialCollarPower_le_of_embedding μ h _)
  · intro h
    refine ⟨_,h,fun Q => ?_⟩
    have hu : polydiscCollar (d+1) (-1) = univ :=
      eq_univ_of_forall fun w => ⟨0,(by norm_num : (-1 : ℝ) < 0).trans_le (norm_nonneg _)⟩
    have hb := polynomial_collar_embedding μ hμ hp (-1) Q
    rw [hu,Measure.restrict_univ] at hb
    exact hb

theorem analytic_compact_collar_iff :
    AnalyticHardyCompact m (d+1) p Φ ↔ collarPolynomialLimit ((torusMeasure m).map W) p = 0 := by
  constructor
  · intro hc
    let K := fun (Q : MvPolynomial (Fin (d+1)) ℂ) z => MvPolynomial.eval (Φ z) Q
    have hk : PolynomialActionCompact m (d+1) p K := fun P hP =>
      hc (fun n w => MvPolynomial.eval w (P n))
        (fun n => (analyticOnNhd_mvPolynomial_eval (P n)).mono (subset_univ _)) hP
    have hb := polynomialCollarPower_limit_le_compact_distance hp hd hΦ hσ ht hk
      (fun P => (differentiable_mvPolynomial_eval P).comp_differentiableOn hd) (C := 0)
      (fun P _ => by simp [K,polyHardy,ENNReal.zero_rpow_of_pos hp])
    simpa [collarPolynomialLimit] using hb
  · intro hz
    obtain ⟨hprob,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
    have hfinite : IsFiniteMeasure ((torusMeasure m).map W) :=
      ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
    exact (oneCoordinate_analytic_compact_iff hp hd hΦ hσ ht).mpr (small_test_zero _ hμ hp hz)

end
end PolydiscLean

