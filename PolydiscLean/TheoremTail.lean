import PolydiscLean.TheoremAllExtension

open MeasureTheory Set Filter Finset
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

def polydiscCollar (d : ℕ) (t : ℝ) : Set (Fin d → ℂ) :=
  {w | ∃ j, t < ‖w j‖}

def polydiscCore (d : ℕ) (t : ℝ) : Set (Fin d → ℂ) :=
  {w | ∀ j, ‖w j‖ ≤ t}

theorem polydiscCore_eq_compl (d : ℕ) (t : ℝ) :
    polydiscCore d t = (polydiscCollar d t)ᶜ := by
  ext w
  simp only [polydiscCore, polydiscCollar, mem_compl_iff, mem_ofPred_eq, not_exists, not_lt]

theorem measurableSet_polydiscCollar (d : ℕ) (t : ℝ) : MeasurableSet (polydiscCollar d t) := by
  have he : polydiscCollar d t = ⋃ j : Fin d, {w | t < ‖w j‖} := by ext; simp [polydiscCollar]
  rw [he]
  exact MeasurableSet.iUnion fun j => (isOpen_lt continuous_const (continuous_apply j).norm).measurableSet

theorem measurableSet_polydiscCore (d : ℕ) (t : ℝ) : MeasurableSet (polydiscCore d t) := by
  rw [polydiscCore_eq_compl]
  exact (measurableSet_polydiscCollar d t).compl

theorem restrict_polydiscCollar_add_core {d : ℕ} (μ : Measure (Fin d → ℂ)) (t : ℝ) :
    μ.restrict (polydiscCollar d t) + μ.restrict (polydiscCore d t) = μ := by
  rw [polydiscCore_eq_compl, Measure.restrict_add_restrict_compl (measurableSet_polydiscCollar d t)]

def polynomialCollarPower {d : ℕ} (μ : Measure (Fin d → ℂ)) (p t : ℝ) : ℝ≥0∞ :=
  ⨆ Q : {Q : MvPolynomial (Fin d) ℂ // polyHardy p (fun z => MvPolynomial.eval z Q) ≤ 1},
    ∫⁻ w in polydiscCollar d t, ‖MvPolynomial.eval w Q.val‖ₑ ^ p ∂μ

theorem polynomialCollarPower_antitone {d : ℕ} (μ : Measure (Fin d → ℂ)) (p : ℝ) :
    Antitone (polynomialCollarPower μ p) := by
  intro s t hst
  unfold polynomialCollarPower
  apply iSup_mono
  intro Q
  exact lintegral_mono_set fun _ ⟨j, hj⟩ => ⟨j, hst.trans_lt hj⟩

theorem polynomialCollarPower_limit {d : ℕ} (μ : Measure (Fin d → ℂ)) (p : ℝ) :
    Tendsto (fun n => polynomialCollarPower μ p (radii n).val) atTop
      (𝓝 (⨅ n, polynomialCollarPower μ p (radii n).val)) :=
  tendsto_atTop_iInf ((polynomialCollarPower_antitone μ p).comp_monotone radii_mono)

theorem polynomialCollarPower_le_of_embedding {d : ℕ}
    (μ : Measure (Fin d → ℂ)) {p : ℝ} {C : ℝ≥0∞}
    (h : ∀ Q : MvPolynomial (Fin d) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      C * polyHardy p (fun z => MvPolynomial.eval z Q)) (t : ℝ) :
    polynomialCollarPower μ p t ≤ C := by
  refine iSup_le fun Q => ?_
  exact ((setLIntegral_le_lintegral _ _).trans (h Q.val)).trans
    ((mul_le_mul' (le_refl C) Q.property).trans_eq (mul_one C))

theorem core_oneCoordinateTestPowerConstantTotal_eq_zero {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) {p s t : ℝ} (hp : 0 < p) (hst : s < 1 - t) :
    oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCore (d + 1) t)) p s = 0 := by
  let ν := μ.restrict (polydiscCore (d + 1) t)
  refine le_antisymm (iSup_le fun j => ?_) zero_le
  refine iInf_le (fun M : {M : ℝ≥0∞ // DiscWindowTestBound ν
    ((torusMeasure d).map boundaryValues) (fun w => w j) j.removeNth
    (fun f => ∃ Q : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w Q)
    p s M} => M.val) ⟨0, ?_⟩
  intro N a u v hs _
  rw [zero_mul]
  unfold testPower
  have hv (w : Fin (d + 1) → ℂ) (hw : w ∈ polydiscCore (d + 1) t) (i : Fin N) :
      w j ∉ discWindow (a i) (u i) := by
    rintro ⟨⟨x, r⟩, hr, he⟩
    have hr0 : 0 ≤ r := (sub_nonneg.mpr (hs i).2.2).trans hr.2.1
    have hnorm : ‖w j‖ = r := by
      rw [← he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
        show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _, mul_one]
    have hwt : ‖w j‖ ≤ t := hw j
    linarith [hr.2.1, (hs i).2.1]
  have hcore := ae_restrict_mem (μ := μ) (measurableSet_polydiscCore (d + 1) t)
  have he : ∀ᵐ w ∂ν, (∑ i, ((fun z : Fin (d + 1) → ℂ => z j) ⁻¹'
      discWindow (a i) (u i)).indicator (fun z => ‖v i (j.removeNth z)‖ₑ ^ 2) w) ^ (p / 2) = 0 := by
    filter_upwards [hcore] with w hw
    have hi (i : Fin N) : w ∉ (fun z : Fin (d + 1) → ℂ => z j) ⁻¹' discWindow (a i) (u i) := hv w hw i
    simp only [indicator_of_notMem (hi _), sum_const_zero, ENNReal.zero_rpow_of_pos (half_pos hp)]
  rw [lintegral_congr_ae he, lintegral_zero]

theorem polynomial_core_integral_tendsto_zero {d : ℕ}
    (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ]
    {p t : ℝ} (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t < 1)
    {Q : ℕ → MvPolynomial (Fin d) ℂ} (hlocal : LocallyNullPolynomials Q) :
    Tendsto (fun n => ∫⁻ w in polydiscCore d t, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  let ν := μ.restrict (polydiscCore d t)
  have hν : ν univ ≠ ∞ := measure_ne_top _ _
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  let b : ℝ≥0∞ := ν univ + 1
  have hb0 : b ≠ 0 := ne_of_gt (by dsimp [b]; positivity)
  have hbtop : b ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hν, ENNReal.one_ne_top⟩
  let ε := (δ / b).toReal ^ (1 / p)
  by_cases hδtop : δ = ∞
  · simp [hδtop]
  have hε : 0 < ε := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (ENNReal.div_ne_zero.mpr ⟨hδ.ne', hbtop⟩)
      (ENNReal.div_ne_top hδtop hb0)) _
  have hpow : ENNReal.ofReal ε ^ p = δ / b := by
    rw [ENNReal.ofReal_rpow_of_nonneg hε.le hp.le]
    unfold ε
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, div_mul_cancel₀ _ hp.ne', Real.rpow_one,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top hδtop hb0)]
  have ht := Metric.tendstoUniformlyOn_iff.mp (hlocal t ht0 ht1) ε hε
  filter_upwards [ht] with n hn
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ε ^ p ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_polydiscCore d t)] with w hw
      apply ENNReal.rpow_le_rpow _ hp.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa only [dist_zero_left] using (hn w hw).le)
    _ ≤ δ := by
      rw [lintegral_const, hpow]
      exact (mul_le_mul' le_rfl (show ν univ ≤ b from le_self_add)).trans_eq (ENNReal.div_mul_cancel hb0 hbtop)

theorem polynomial_embedding_limsup_le_collar {d : ℕ}
    (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) {Q : ℕ → MvPolynomial (Fin d) ℂ}
    (hlocal : LocallyNullPolynomials Q)
    (hQ : ∀ n, polyHardy p (fun z => MvPolynomial.eval z (Q n)) ≤ 1) :
    Filter.limsup (fun n => ∫⁻ w, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ) atTop ≤
      ⨅ k, polynomialCollarPower μ p (radii k).val := by
  apply le_iInf
  intro k
  let t := (radii k).val
  let C := polynomialCollarPower μ p t
  let I := fun n => ∫⁻ w in polydiscCore d t, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ
  have hc (n : ℕ) : (∫⁻ w, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ) ≤ C + I n := by
    have hsplit := restrict_polydiscCollar_add_core μ t
    rw [← hsplit, lintegral_add_measure]
    have he : (∫⁻ w in polydiscCollar d t, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ) ≤ C :=
      le_iSup (fun R : {P : MvPolynomial (Fin d) ℂ //
        polyHardy p (fun z => MvPolynomial.eval z P) ≤ 1} =>
          ∫⁻ w in polydiscCollar d t, ‖MvPolynomial.eval w R.val‖ₑ ^ p ∂μ) ⟨Q n, hQ n⟩
    exact add_le_add he le_rfl
  have hI : Tendsto I atTop (𝓝 0) :=
    polynomial_core_integral_tendsto_zero μ hp (radii k).property.1.le (radii k).property.2 hlocal
  have hT : Tendsto (fun n => C + I n) atTop (𝓝 C) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).add hI
  exact (limsup_le_limsup (Eventually.of_forall hc) (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    hT.limsup_eq

set_option maxHeartbeats 600000 in
theorem polynomial_comp_limsup_le_collar {m d : ℕ}
    {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {p : ℝ} (hp : 0 < p) {Q : ℕ → MvPolynomial (Fin d) ℂ}
    (hlocal : LocallyNullPolynomials Q)
    (hQ : ∀ n, polyHardy p (fun z => MvPolynomial.eval z (Q n)) ≤ 1) :
    Filter.limsup (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q n))) atTop ≤
      ⨅ k, polynomialCollarPower ((torusMeasure m).map W) p (radii k).val := by
  obtain ⟨hprob, _, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  let μ : Measure (Fin d → ℂ) := (torusMeasure m).map W
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  let F : ℕ → ℝ≥0∞ := fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q n))
  let E : ℕ → ℝ≥0∞ := fun n => ∫⁻ w, ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ∂μ
  have he : F = E := by
    funext n
    let f : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w (Q n)
    have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval (Q n)
    exact hpush p hp f hf.continuous hf.differentiableOn
  change Filter.limsup F atTop ≤ ⨅ k, polynomialCollarPower μ p (radii k).val
  rw [he]
  exact @polynomial_embedding_limsup_le_collar d μ hfinite p hp Q hlocal hQ

theorem polynomial_coordinate_shift_eval {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (j : Fin d) (N : ℕ) (Q : MvPolynomial (Fin d) ℂ) (w : Fin d → ℂ) :
    ‖MvPolynomial.eval w (MvPolynomial.X j ^ N * Q)‖ₑ ^ p =
      ENNReal.ofReal (‖w j‖ ^ N) ^ p * ‖MvPolynomial.eval w Q‖ₑ ^ p := by
  rw [← ofReal_norm, map_mul, map_pow, MvPolynomial.eval_X, norm_mul, norm_pow,
    ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _), ENNReal.mul_rpow_of_nonneg _ _ hp, ofReal_norm]

theorem polynomial_coordinate_shift_hardy_le {d : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (j : Fin d) (N : ℕ) (Q : MvPolynomial (Fin d) ℂ) :
    polyHardy p (fun z => MvPolynomial.eval z (MvPolynomial.X j ^ N * Q)) ≤
      polyHardy p (fun z => MvPolynomial.eval z Q) := by
  apply iSup_mono
  intro r
  apply lintegral_mono
  intro u
  dsimp only
  rw [polynomial_coordinate_shift_eval hp]
  have hn : ‖ray u r.val j‖ ≤ 1 := (ray_radius_mem u r j).le
  have hpow : ENNReal.ofReal (‖ray u r.val j‖ ^ N) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (show ‖ray u r.val j‖ ^ N ≤ 1 from pow_le_one₀ (norm_nonneg _) hn)
  exact mul_le_of_le_one_left' (ENNReal.rpow_le_one hpow hp)

theorem polynomial_collar_integral_coordinate_shift {d : ℕ}
    (μ : Measure (Fin d → ℂ)) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t)
    (N : ℕ) (Q : MvPolynomial (Fin d) ℂ) :
    (ENNReal.ofReal (t ^ N)) ^ p * (∫⁻ w in polydiscCollar d t, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      ∑ j : Fin d, ∫⁻ w, ‖MvPolynomial.eval w (MvPolynomial.X j ^ N * Q)‖ₑ ^ p ∂μ := by
  let ν := μ.restrict (polydiscCollar d t)
  let F := fun (P : MvPolynomial (Fin d) ℂ) w => ‖MvPolynomial.eval w P‖ₑ ^ p
  have hF (P : MvPolynomial (Fin d) ℂ) : Measurable (F P) :=
    (differentiable_mvPolynomial_eval P).continuous.measurable.eNorm.pow_const _
  change (ENNReal.ofReal (t ^ N)) ^ p * (∫⁻ w, F Q w ∂ν) ≤
    ∑ j : Fin d, ∫⁻ w, F (MvPolynomial.X j ^ N * Q) w ∂μ
  rw [← lintegral_const_mul _ (hF Q)]
  calc
    _ ≤ ∫⁻ w, ∑ j : Fin d, F (MvPolynomial.X j ^ N * Q) w ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_polydiscCollar d t)] with w hw
      obtain ⟨j, hj⟩ := hw
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => zero_le (α := ℝ≥0∞)) (mem_univ j))
      simp only [F, polynomial_coordinate_shift_eval hp]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht hj.le N)) hp) le_rfl
    _ ≤ ∫⁻ w, ∑ j : Fin d, F (MvPolynomial.X j ^ N * Q) w ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_finsetSum _ (fun j _ => hF (MvPolynomial.X j ^ N * Q))

theorem polynomial_eval_zero_on_closed_of_polyHardy_eq_zero {d : ℕ} {p : ℝ} (hp : 0 < p)
    (Q : MvPolynomial (Fin d) ℂ) (hQ : polyHardy p (fun z => MvPolynomial.eval z Q) = 0)
    {w : Fin d → ℂ} (hw : w ∈ closedPolydisc d) : MvPolynomial.eval w Q = 0 := by
  have hf := differentiable_mvPolynomial_eval Q
  have hmem (n : ℕ) : ((radii n).val : ℂ) • w ∈ polydisc d := by
    intro j
    change ‖((radii n).val : ℂ) * w j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radii n).property.1]
    exact (mul_le_of_le_one_right (radii n).property.1.le (hw j)).trans_lt (radii n).property.2
  have ht := hf.continuous.continuousAt.tendsto.comp (polydisc_radial_dilation_tendsto w)
  have hzero (n : ℕ) : MvPolynomial.eval (((radii n).val : ℂ) • w) Q = 0 :=
    poly_eval_zero_of_polyHardy_eq_zero hp hf.differentiableOn hQ (hmem n)
  exact tendsto_nhds_unique ht (by simpa only [Function.comp_def, hzero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))

theorem polynomial_collar_embedding {d : ℕ} (μ : Measure (Fin d → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) {p : ℝ} (hp : 0 < p) (t : ℝ)
    (Q : MvPolynomial (Fin d) ℂ) :
    (∫⁻ w in polydiscCollar d t, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      polynomialCollarPower μ p t * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  let B := polyHardy p (fun w => MvPolynomial.eval w Q)
  let ν := μ.restrict (polydiscCollar d t)
  by_cases hB0 : B = 0
  · change (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂ν) ≤ polynomialCollarPower μ p t * B
    rw [hB0, mul_zero]
    have hW := ae_mono (Measure.restrict_le_self (μ := μ) (s := polydiscCollar d t)) hμ
    have he : (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂ν) = ∫⁻ _, 0 ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hW] with w hw
      rw [polynomial_eval_zero_on_closed_of_polyHardy_eq_zero hp Q hB0 hw, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp]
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
    have hI : (∫⁻ w, ‖MvPolynomial.eval w P‖ₑ ^ p ∂ν) =
        B⁻¹ * ∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂ν := by
      have hm : Measurable (fun w => ‖MvPolynomial.eval w Q‖ₑ ^ p) :=
        (differentiable_mvPolynomial_eval Q).continuous.measurable.eNorm.pow_const _
      rw [← lintegral_const_mul _ hm, ← hpow]
      simp only [congrFun hPeval, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have hM : (∫⁻ w, ‖MvPolynomial.eval w P‖ₑ ^ p ∂ν) ≤ polynomialCollarPower μ p t :=
      le_iSup (fun S : {R : MvPolynomial (Fin d) ℂ // polyHardy p (fun z => MvPolynomial.eval z R) ≤ 1} =>
        ∫⁻ w, ‖MvPolynomial.eval w S.val‖ₑ ^ p ∂ν) ⟨P, hP⟩
    rw [hI] at hM
    have h := mul_le_mul' (le_refl B) hM
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBfin, one_mul, mul_comm B] at h

theorem oneCoordinateTestPowerConstantTotal_mono_measure {d : ℕ}
    {μ ν : Measure (Fin (d + 1) → ℂ)} (h : μ ≤ ν) (p s : ℝ) :
    oneCoordinateTestPowerConstantTotal μ p s ≤ oneCoordinateTestPowerConstantTotal ν p s := by
  apply iSup_mono
  intro j
  apply le_iInf
  intro M
  refine iInf_le (fun D : {D : ℝ≥0∞ // DiscWindowTestBound μ
    ((torusMeasure d).map boundaryValues) (fun w => w j) j.removeNth
    (fun f => ∃ Q : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w Q)
    p s D} => D.val) ⟨M.val, ?_⟩
  intro N a t v hs hv
  exact (lintegral_mono' h le_rfl).trans (M.property N a t v hs hv)

theorem collar_testPower_le_polynomialCollarPower {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ Q : MvPolynomial (Fin (d + 1)) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      C * polyHardy p (fun w => MvPolynomial.eval w Q)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ t : ℝ,
      oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d + 1) t)) p 1 ≤
        K * polynomialCollarPower μ p t := by
  obtain ⟨K, hK, htest⟩ := necessity_bounded_of_poly_measure (d := d) hp
  refine ⟨K, hK, fun t => ?_⟩
  let ν := μ.restrict (polydiscCollar (d + 1) t)
  have hν : ∀ᵐ w ∂ν, w ∈ closedPolydisc (d + 1) := ae_mono Measure.restrict_le_self hμ
  have hM : polynomialCollarPower μ p t ≠ ∞ :=
    ne_top_of_le_ne_top hC (polynomialCollarPower_le_of_embedding μ h t)
  exact htest ν hν hM (polynomial_collar_embedding μ hμ hp t)

theorem collar_testPower_antitone {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ)) (p : ℝ) :
    Antitone (fun t => oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d + 1) t)) p 1) := by
  intro s t hst
  have hs : polydiscCollar (d + 1) t ⊆ polydiscCollar (d + 1) s :=
    fun _ ⟨j, hj⟩ => ⟨j, hst.trans_lt hj⟩
  exact oneCoordinateTestPowerConstantTotal_mono_measure (Measure.restrict_mono hs le_rfl) p 1

theorem collar_testPower_le_polynomialCollarPower_limit {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ Q : MvPolynomial (Fin (d + 1)) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      C * polyHardy p (fun w => MvPolynomial.eval w Q)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      (⨅ n, oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d + 1) (radii n).val)) p 1) ≤
        K * ⨅ n, polynomialCollarPower μ p (radii n).val := by
  obtain ⟨K, hK, htest⟩ := collar_testPower_le_polynomialCollarPower μ hμ hp hC h
  refine ⟨K, hK, ?_⟩
  have hA := tendsto_atTop_iInf ((collar_testPower_antitone μ p).comp_monotone radii_mono)
  have hM := (ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp (polynomialCollarPower_limit μ p)
  exact le_of_tendsto_of_tendsto' hA hM (fun n => htest (radii n).val)

end

end PolydiscLean
