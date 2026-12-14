import PolydiscLean.PolynomialEssentialPower

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem analytic_compact_output_dilation {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (r : Radius) :
    AnalyticHardyCompact m (d + 1) p (fun z => (r.val : ℂ) • Φ z) := by
  let Ψ := fun z => (r.val : ℂ) • Φ z
  have hΨd : DifferentiableOn ℂ Ψ (polydisc m) := hd.const_smul (r.val : ℂ)
  have hΨ : MapsTo Ψ (polydisc m) (polydisc (d + 1)) := by
    intro z hz j
    change ‖(r.val : ℂ) * Φ z j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
    exact (mul_le_of_le_one_right r.property.1.le (hΦ hz j).le).trans_lt r.property.2
  obtain ⟨σ, W, hσ, ht, _, hW, _⟩ := holomorphic_pushforward_exists hd hΦ
  let V := fun u => (r.val : ℂ) • W u
  have hV : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Ψ (ray u (radii (σ n)).val)) atTop (𝓝 (V u)) :=
    ht.mono fun _ hu => (continuous_const_smul _).continuousAt.tendsto.comp hu
  let ν := (torusMeasure m).map V
  have hVmeas : AEMeasurable V (torusMeasure m) := by
    have := (trace_distribution hΨd.continuousOn (fun z hz j => (hΨ hz j).le) hV).1
    exact this
  have hcore : ∀ᵐ w ∂ν, w ∈ polydiscCore (d + 1) r.val := by
    apply (ae_map_iff hVmeas (measurableSet_polydiscCore (d + 1) r.val)).mpr
    have hWmeas : AEMeasurable W (torusMeasure m) :=
      (trace_distribution hd.continuousOn (fun z hz j => (hΦ hz j).le) ht).1
    have hclosed : IsClosed (closedPolydisc (d + 1)) := by
      have he : closedPolydisc (d + 1) = ⋂ j : Fin (d + 1), {w | ‖w j‖ ≤ 1} := by
        ext; simp [closedPolydisc]
      rw [he]
      exact isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const
    filter_upwards [(ae_map_iff hWmeas hclosed.measurableSet).mp hW] with u hu
    intro j
    change ‖(r.val : ℂ) * W u j‖ ≤ r.val
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
    exact mul_le_of_le_one_right r.property.1.le (hu j)
  apply (oneCoordinate_analytic_compact_iff hp hΨd hΨ hσ.tendsto_atTop hV).mpr
  have hEq : ν.restrict (polydiscCore (d + 1) r.val) = ν := Measure.restrict_eq_self_of_ae_mem hcore
  have hsmall : ∀ᶠ s in (𝓝[>] (0 : ℝ)), s < 1 - r.val :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr r.property.2))
  refine tendsto_const_nhds.congr' (hsmall.mono fun s hs => ?_)
  simpa only [hEq] using (core_oneCoordinateTestPowerConstantTotal_eq_zero ν hp hs).symm

def analyticDilationAction {m d : ℕ} (Φ : (Fin m → ℂ) → Fin d → ℂ) (r : ℝ) :
    ((Fin d → ℂ) → ℂ) →ₗ[ℂ] ((Fin m → ℂ) → ℂ) where
  toFun f z := f ((r : ℂ) • Φ z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def AnalyticActionCompact (m d : ℕ) (p : ℝ) (K : ((Fin d → ℂ) → ℂ) → ((Fin m → ℂ) → ℂ)) :
    Prop :=
  ∀ f : ℕ → (Fin d → ℂ) → ℂ, (∀ n, AnalyticOnNhd ℂ (f n) (polydisc d)) →
    (∀ n, polyHardy p (f n) ≤ 1) →
    ∃ (ψ : ℕ → ℕ) (g : (Fin m → ℂ) → ℂ), StrictMono ψ ∧
      DifferentiableOn ℂ g (polydisc m) ∧ polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => K (f (ψ n)) z - g z)) atTop (𝓝 0)

def analyticHardyEssentialPower {m d : ℕ} (p : ℝ) (Φ : (Fin m → ℂ) → Fin d → ℂ) : ℝ≥0∞ :=
  ⨅ K : {K : ((Fin d → ℂ) → ℂ) →ₗ[ℂ] ((Fin m → ℂ) → ℂ) //
      AnalyticActionCompact m d p K ∧ ∀ f, AnalyticOnNhd ℂ f (polydisc d) →
        DifferentiableOn ℂ (K f) (polydisc m)},
    ⨆ f : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (polydisc d) ∧ polyHardy p f ≤ 1},
      polyHardy p (fun z => f.val (Φ z) - K.val f.val z)

def polynomialEvaluationLinear {d : ℕ} : MvPolynomial (Fin d) ℂ →ₗ[ℂ] ((Fin d → ℂ) → ℂ) where
  toFun P w := MvPolynomial.eval w P
  map_add' P Q := by ext z; exact map_add _ _ _
  map_smul' c P := by
    ext z
    change MvPolynomial.eval z (c • P) = c * MvPolynomial.eval z P
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

theorem polynomialEssentialPower_le_analyticHardyEssentialPower {m d : ℕ} (p : ℝ)
    (Φ : (Fin m → ℂ) → Fin d → ℂ) :
    polynomialEssentialPower p Φ ≤ analyticHardyEssentialPower p Φ := by
  apply le_iInf
  intro K
  let J := K.val.comp polynomialEvaluationLinear
  have hJ : PolynomialActionCompact m d p J := by
    intro Q hQ
    exact K.property.1 (fun n w => MvPolynomial.eval w (Q n))
      (fun n => (analyticOnNhd_mvPolynomial_eval (Q n)).mono (subset_univ _)) hQ
  have hdJ (Q : MvPolynomial (Fin d) ℂ) : DifferentiableOn ℂ (J Q) (polydisc m) :=
    K.property.2 _ ((analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _))
  refine (iInf_le _ ⟨J, hJ, hdJ⟩).trans (iSup_le fun Q => ?_)
  let f : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w Q.val
  have hf : AnalyticOnNhd ℂ f (polydisc d) :=
    (analyticOnNhd_mvPolynomial_eval Q.val).mono (subset_univ _)
  exact le_iSup (fun F : {f : (Fin d → ℂ) → ℂ // AnalyticOnNhd ℂ f (polydisc d) ∧ polyHardy p f ≤ 1} =>
    polyHardy p (fun z => F.val (Φ z) - K.val F.val z)) ⟨f, hf, Q.property⟩

set_option maxHeartbeats 650000 in
theorem polynomial_dilation_integral_le_error_power {d : ℕ} (μ : Measure (Fin d → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) {p : ℝ} (hp : 0 < p) (r : Radius)
    (Q : MvPolynomial (Fin d) ℂ) :
    (∫⁻ w, ‖MvPolynomial.eval w Q - MvPolynomial.eval ((r.val : ℂ) • w) Q‖ₑ ^ p ∂μ) ≤
      polynomialDilationErrorPower μ p r.val * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  let B := polyHardy p (fun w => MvPolynomial.eval w Q)
  by_cases hB0 : B = 0
  · change _ ≤ polynomialDilationErrorPower μ p r.val * B
    rw [hB0, mul_zero]
    have hz (w : Fin d → ℂ) (hw : w ∈ closedPolydisc d) :
        (r.val : ℂ) • w ∈ closedPolydisc d := by
      intro j
      change ‖(r.val : ℂ) * w j‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
      exact (mul_le_of_le_one_right r.property.1.le (hw j)).trans r.property.2.le
    have he : (∫⁻ w, ‖MvPolynomial.eval w Q - MvPolynomial.eval ((r.val : ℂ) • w) Q‖ₑ ^ p ∂μ) =
        ∫⁻ _, 0 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hμ] with w hw
      rw [polynomial_eval_zero_on_closed_of_polyHardy_eq_zero hp Q hB0 hw,
        polynomial_eval_zero_on_closed_of_polyHardy_eq_zero hp Q hB0 (hz w hw),
        sub_zero, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
    rw [he, lintegral_zero]
  · have hBfin : B ≠ ∞ := poly_mvPoly_ne_top hp Q
    let c : ℝ := B.toReal ^ (-(1 / p))
    have hc : 0 < c := Real.rpow_pos_of_pos (ENNReal.toReal_pos hB0 hBfin) _
    let P := MvPolynomial.C (c : ℂ) * Q
    have hpow : ‖(c : ℂ)‖ₑ ^ p = B⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
        ENNReal.ofReal_rpow_of_nonneg hc.le hp.le]
      dsimp only [c]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg, show -(1 / p) * p = -1 by field_simp,
        Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBfin),
        ENNReal.ofReal_toReal hBfin]
    have hPeval : (fun w => MvPolynomial.eval w P) = fun w => (c : ℂ) * MvPolynomial.eval w Q := by
      ext w
      simp [P]
    have hP : polyHardy p (fun w => MvPolynomial.eval w P) ≤ 1 := by
      rw [hPeval, polyHardy_smul hp, hpow, ENNReal.inv_mul_cancel hB0 hBfin]
    let J := fun R : MvPolynomial (Fin d) ℂ =>
      ∫⁻ w, ‖MvPolynomial.eval w R - MvPolynomial.eval ((r.val : ℂ) • w) R‖ₑ ^ p ∂μ
    have hJ : J P = B⁻¹ * J Q := by
      have hcQ := (differentiable_mvPolynomial_eval Q).continuous
      have hm : Measurable (fun w => ‖MvPolynomial.eval w Q -
          MvPolynomial.eval ((r.val : ℂ) • w) Q‖ₑ ^ p) :=
        (hcQ.sub (hcQ.comp (continuous_const_smul _))).measurable.eNorm.pow_const _
      unfold J
      rw [← lintegral_const_mul _ hm, ← hpow]
      simp only [congrFun hPeval, ← mul_sub, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have hM : J P ≤ polynomialDilationErrorPower μ p r.val :=
      le_iSup (fun S : {R : MvPolynomial (Fin d) ℂ // polyHardy p (fun w => MvPolynomial.eval w R) ≤ 1} =>
        J S.val) ⟨P, hP⟩
    rw [hJ] at hM
    have hh := mul_le_mul' (le_refl B) hM
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBfin, one_mul, mul_comm B] at hh

set_option maxHeartbeats 800000 in
theorem analytic_dilation_error_le_polynomialDilationErrorPower {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin d → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (r : Radius) {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    (hfu : polyHardy p f ≤ 1) :
    polyHardy p (fun z => f (Φ z) - analyticDilationAction Φ r.val f z) ≤
      ((2 : ℝ≥0∞) ^ p * 2) * polynomialDilationErrorPower ((torusMeasure m).map W) p r.val := by
  obtain ⟨Q, hQ, hpoint⟩ := holomorphic_unit_polynomial_approx hp hf hfu
  obtain ⟨_, hs, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  let μ := (torusMeasure m).map W
  let D := fun n z => MvPolynomial.eval (Φ z) (Q n) -
    MvPolynomial.eval ((r.val : ℂ) • Φ z) (Q n)
  have hc (n : ℕ) : ContinuousOn (D n) (polydisc m) := by
    have hf' := (differentiable_mvPolynomial_eval (Q n)).continuous
    exact (hf'.comp_continuousOn hd.continuousOn).sub
      (hf'.comp_continuousOn ((continuous_const_smul _).comp_continuousOn hd.continuousOn))
  have hbound (n : ℕ) : polyHardy p (D n) ≤
      ((2 : ℝ≥0∞) ^ p * 2) * polynomialDilationErrorPower μ p r.val := by
    let R := Q n - dilateMvPolynomial r.val (Q n)
    let G : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w R
    have hG : Differentiable ℂ G := differentiable_mvPolynomial_eval R
    have he : polyHardy p (D n) =
        ∫⁻ w, ‖MvPolynomial.eval w (Q n) - MvPolynomial.eval ((r.val : ℂ) • w) (Q n)‖ₑ ^ p ∂μ := by
      simpa only [D, R, G, Function.comp_def, map_sub, eval_dilateMvPolynomial] using
        hpush p hp G hG.continuous hG.differentiableOn
    rw [he, mul_comm ((2 : ℝ≥0∞) ^ p * 2)]
    exact (polynomial_dilation_integral_le_error_power μ hs hp r (Q n)).trans (mul_le_mul' le_rfl (hQ n))
  refine polyHardy_le_of_pointwise_limit hc (fun z hz => ?_) (Eventually.of_forall hbound)
  have hw : (r.val : ℂ) • Φ z ∈ polydisc d := by
    intro j
    change ‖(r.val : ℂ) * Φ z j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
    exact (mul_le_of_le_one_right r.property.1.le (hΦ hz j).le).trans_lt r.property.2
  exact (hpoint _ (hΦ hz)).sub (hpoint _ hw)

set_option maxHeartbeats 800000 in
theorem analyticHardyEssentialPower_le_collar {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    analyticHardyEssentialPower p Φ ≤ ((2 : ℝ≥0∞) ^ p * 2) ^ 2 *
      ⨅ n, polynomialCollarPower ((torusMeasure m).map W) p (radii n).val := by
  let μ := (torusMeasure m).map W
  obtain ⟨hprob, _, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  let hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  let B := (2 : ℝ≥0∞) ^ p * 2
  have hB : B ≠ ∞ := by dsimp [B]; finiteness
  have hApprox (r : Radius) : analyticHardyEssentialPower p Φ ≤ B * polynomialDilationErrorPower μ p r.val := by
    let K := analyticDilationAction Φ r.val
    have hc : AnalyticActionCompact m (d + 1) p K := analytic_compact_output_dilation hp hd hΦ r
    have hkd (f : (Fin (d + 1) → ℂ) → ℂ) (hf : AnalyticOnNhd ℂ f (polydisc (d + 1))) :
        DifferentiableOn ℂ (K f) (polydisc m) := by
      apply hf.differentiableOn.comp (hd.const_smul (r.val : ℂ))
      intro z hz j
      change ‖(r.val : ℂ) * Φ z j‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
      exact (mul_le_of_le_one_right r.property.1.le (hΦ hz j).le).trans_lt r.property.2
    let E := fun J : {J : ((Fin (d + 1) → ℂ) → ℂ) →ₗ[ℂ] ((Fin m → ℂ) → ℂ) //
        AnalyticActionCompact m (d + 1) p J ∧ ∀ f, AnalyticOnNhd ℂ f (polydisc (d + 1)) →
          DifferentiableOn ℂ (J f) (polydisc m)} =>
      ⨆ f : {f : (Fin (d + 1) → ℂ) → ℂ // AnalyticOnNhd ℂ f (polydisc (d + 1)) ∧ polyHardy p f ≤ 1},
        polyHardy p (fun z => f.val (Φ z) - J.val f.val z)
    have hE : analyticHardyEssentialPower p Φ ≤ E ⟨K, hc, hkd⟩ := iInf_le E ⟨K, hc, hkd⟩
    refine hE.trans (iSup_le fun f => ?_)
    exact analytic_dilation_error_le_polynomialDilationErrorPower hp hd hΦ hσ ht r f.property.1 f.property.2
  have hEach (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
      analyticHardyEssentialPower p Φ ≤ B ^ 2 * polynomialCollarPower μ p t := by
    obtain ⟨C, _, hC⟩ := polynomial_dilation_error_le_collar μ hp ht0 ht1
    let D := fun n => ENNReal.ofReal (C * (1 - (radii n).val)) ^ p * μ univ
    let A := B * polynomialCollarPower μ p t
    have ht₁ : Tendsto (fun n => C * (1 - (radii n).val)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using
        (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub radii_tendsto)
    have ht₂ : Tendsto (fun n => ENNReal.ofReal (C * (1 - (radii n).val))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht₁
    have ht₃ : Tendsto (fun n => ENNReal.ofReal (C * (1 - (radii n).val)) ^ p) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp] using
        (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp ht₂
    have htD : Tendsto D atTop (𝓝 0) := by
      simpa only [D, Function.comp_def, zero_mul] using
        (ENNReal.continuous_mul_const (measure_ne_top μ univ)).continuousAt.tendsto.comp ht₃
    have hclose : ∀ᶠ n in atTop, 1 - (1 - t) / 4 < (radii n).val :=
      (tendsto_order.mp radii_tendsto).1 _ (by linarith)
    have hle : ∀ᶠ n in atTop, analyticHardyEssentialPower p Φ ≤ B * (A + D n) :=
      hclose.mono fun n hn => (hApprox (radii n)).trans (mul_le_mul' le_rfl (hC (radii n) hn.le))
    have hlim : Tendsto (fun n => B * (A + D n)) atTop (𝓝 (B * A)) := by
      simpa only [Function.comp_def, add_zero] using
        (ENNReal.continuous_const_mul hB).continuousAt.tendsto.comp ((tendsto_const_nhds (x := A)).add htD)
    simpa only [A, sq, mul_assoc] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
  change _ ≤ B ^ 2 * ⨅ n, polynomialCollarPower μ p (radii n).val
  have h0 : B ^ 2 ≠ 0 := by dsimp [B]; positivity
  rw [ENNReal.mul_iInf_of_ne h0 (ENNReal.pow_ne_top hB)]
  exact le_iInf fun n => hEach _ (radii n).property.1.le (radii n).property.2

theorem collar_le_analyticHardyEssentialPower {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    (⨅ n, polynomialCollarPower ((torusMeasure m).map W) p (radii n).val) ≤
      ((((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p))) /
        (ENNReal.ofReal (1 / 2)) ^ p) * analyticHardyEssentialPower p Φ :=
  (collar_le_polynomialEssentialPower hp hd hΦ hσ ht).trans
    (mul_le_mul' le_rfl (polynomialEssentialPower_le_analyticHardyEssentialPower p Φ))

end

end PolydiscLean
