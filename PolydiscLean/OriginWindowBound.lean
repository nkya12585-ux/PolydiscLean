import PolydiscLean.TheoremAllSufficiency
import PolydiscLean.SharpPointEval
import Mathlib.Probability.Independence.Integration

open MeasureTheory Filter Set AddCircle Metric Finset
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem haar1_circleArc_le_length (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    haar1 (circleArc a t) ≤ ENNReal.ofReal t := by
  have hsub : circleArc a t ⊆ closedBall (a : Circle1) (t / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← AddCircle.coe_sub]
    have h : |x - a| ≤ t / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr
      (h.trans (by simp only [abs_one]; linarith))]
    exact h
  refine (measure_mono hsub).trans_eq ?_
  have hhaar : (volume : Measure Circle1) = haar1 := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (volume_eq_smul_haarAddCircle : (volume : Measure Circle1) = ENNReal.ofReal 1 • haar1)
  rw [← hhaar, AddCircle.volume_closedBall,
    show 2 * (t / 2) = t by ring, min_eq_right ht]

set_option maxHeartbeats 700000 in
theorem windowPeak_boundary_power_le_length {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1)
    (L : ℕ) (hL : 1 < (L : ℝ) * r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (a : ℝ) (t : ℝ), 0 < t → t ≤ 1 →
      (∫⁻ u, ‖windowPeak t (boundaryPoint (a : Circle1)) (boundaryPoint u) L‖ₑ ^ p ∂haar1) ≤
        K * ENNReal.ofReal t := by
  have hp := hr.trans hrp
  obtain ⟨K, hK, hpin⟩ := boundary_peak_pin haar1 hr hrp hr1 L hL
  refine ⟨K ^ (p / r), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK, fun a t ht ht1 => ?_⟩
  let A : Fin 1 → ℝ := fun _ => a
  let T : Fin 1 → ℝ := fun _ => t
  let V : Fin 1 → Circle1 → ℂ := fun _ _ => 1
  let F : Circle1 → ℝ≥0∞ := fun u => ‖windowPeak t (boundaryPoint (a : Circle1)) (boundaryPoint u) L‖ₑ ^ p
  have he (z : Circle1 × Circle1) :
      ‖peakVector L A T (arcRepresentative z.2) 1 (fun i => V i z.1)‖ₑ ^ p = F z.2 := by
    unfold peakVector
    rw [euclidean_enorm_power _ hp.le]
    simp only [A, T, V, F, Complex.ofReal_one, one_mul, mul_one, arcRepresentative_coe,
      Fin.sum_univ_one, ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (p / 2) = p by ring]
  have hm : Measurable F := by
    unfold F windowPeak windowDenom boundaryPoint
    fun_prop
  have hint : (∫⁻ z : Circle1 × Circle1, F z.2 ∂haar1.prod haar1) = ∫⁻ u, F u ∂haar1 := by
    have hm' : Measurable (fun z : Circle1 × Circle1 => F z.2) := hm.comp measurable_snd
    rw [lintegral_prod (fun z : Circle1 × Circle1 => F z.2) hm'.aemeasurable]
    simp
  have hArc : arcFamilyPower haar1 p (fun i => circleArc (A i) (T i)) V = haar1 (circleArc a t) := by
    unfold arcFamilyPower
    have he' (u x : Circle1) :
        (∑ i, (circleArc (A i) (T i)).indicator (fun _ => ‖V i u‖ₑ ^ 2) x) ^ (p / 2) =
          (circleArc a t).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      by_cases hx : x ∈ circleArc a t
      · simp [A, T, V, hx]
      · simp [A, T, V, hx, ENNReal.zero_rpow_of_pos (half_pos hp)]
    simp_rw [he', lintegral_indicator (measurable_circleArc a t), lintegral_const, one_mul]
    simp
  have h := hpin 1 A T V (fun _ => ⟨ht, ht1⟩) (fun _ => measurable_const)
  simp_rw [he, hint, hArc] at h
  have hpower := ENNReal.rpow_le_rpow h (show 0 ≤ p / r by positivity)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    show (r / p) * (p / r) = 1 by field_simp, ENNReal.rpow_one, ENNReal.rpow_one] at hpower
  exact hpower.trans (mul_le_mul' le_rfl (haar1_circleArc_le_length a ht1))

theorem windowPeak_near_origin_value {z : ℂ} (hz : z ∈ unitDisc) (L : ℕ) :
    (1 / 2 : ℝ) ^ L ≤ ‖windowPeak (1 - ‖z‖) (boundaryPoint (discAngle z : Circle1)) z L‖ := by
  let ξ := boundaryPoint (discAngle z : Circle1)
  have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
  have ht : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have ht1 : 1 - ‖z‖ ≤ 1 := sub_le_self _ (norm_nonneg _)
  have hc : ‖z - ξ‖ = 1 * (1 - ‖z‖) := by
    have he : (‖z‖ : ℂ) * ξ = z := mul_boundaryPoint_discAngle z
    calc
      ‖z - ξ‖ = ‖((‖z‖ : ℂ) - 1) * ξ‖ := by rw [sub_mul, he, one_mul]
      _ = 1 * (1 - ‖z‖) := by
        rw [norm_mul, hξ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hz)]
        ring
  simpa only [one_add_one_eq_two, ξ] using
    peak_lower ht ht1 (show 0 < (1 : ℝ) by norm_num) hξ hz.le hc.le L

set_option maxHeartbeats 800000 in
theorem approximating_origin_peaks {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1)
    (L : ℕ) (hL : 1 < (L : ℝ) * r) :
    ∃ c K : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ z ∈ unitDisc, ∃ Q : Polynomial ℂ, c ≤ ‖Q.eval z‖ₑ ^ p ∧
        (∫⁻ u, ‖Q.eval (boundaryPoint u)‖ₑ ^ p ∂haar1) ≤ K * ENNReal.ofReal (1 - ‖z‖) := by
  have hp := hr.trans hrp
  obtain ⟨J, hJ, hj⟩ := windowPeak_boundary_power_le_length hr hrp hr1 L hL
  let b : ℝ := (1 / 2 : ℝ) ^ L / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < ENNReal.ofReal b ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hb) ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal b ^ p, (2 : ℝ≥0∞) ^ p * (J + 1), hc, by finiteness,
    ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.mpr ⟨hJ, ENNReal.one_ne_top⟩), ?_⟩
  intro z hz
  let t := 1 - ‖z‖
  let a := discAngle z
  let ξ := boundaryPoint (a : Circle1)
  have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
  have ht : 0 < t := sub_pos.mpr hz
  have ht1 : t ≤ 1 := sub_le_self _ (norm_nonneg _)
  let ε := min b (t ^ (1 / p))
  have hε : 0 < ε := lt_min hb (Real.rpow_pos_of_pos ht _)
  have hεp : ENNReal.ofReal ε ^ p ≤ ENNReal.ofReal t := by
    rw [ENNReal.ofReal_rpow_of_nonneg hε.le hp.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      ε ^ p ≤ (t ^ (1 / p)) ^ p := Real.rpow_le_rpow hε.le (min_le_right _ _) hp.le
      _ = t := by rw [← Real.rpow_mul ht.le, div_mul_cancel₀ _ hp.ne', Real.rpow_one]
  have htend : Tendsto (fun n : ℕ => (L : ℝ) * (1 - t) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (L : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht1) (sub_lt_self _ ht))
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 _ hε).exists
  let Q := windowPeakPoly t ξ L N
  have he (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖windowPeak t ξ w L - Q.eval w‖ ≤ ε :=
    (windowPeak_poly_approx ht ht1 hξ L N hw).trans hN.le
  refine ⟨Q, ?_, ?_⟩
  · have hpeak := windowPeak_near_origin_value hz L
    have hnorm : b ≤ ‖Q.eval z‖ := by
      have htri : ‖windowPeak t ξ z L‖ ≤ ‖windowPeak t ξ z L - Q.eval z‖ + ‖Q.eval z‖ := by
        convert norm_add_le (windowPeak t ξ z L - Q.eval z) (Q.eval z) using 1 <;> simp
      have hsmall := (he z hz.le).trans (min_le_left _ _)
      change (1 / 2 : ℝ) ^ L ≤ ‖windowPeak t ξ z L‖ at hpeak
      dsimp [b] at hsmall ⊢
      linarith
    rw [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hnorm) hp.le
  · let F := fun u => ‖windowPeak t ξ (boundaryPoint u) L‖ₑ ^ p
    have hm : Measurable F := by
      unfold F windowPeak windowDenom boundaryPoint
      fun_prop
    calc
      _ ≤ ∫⁻ u, (2 : ℝ≥0∞) ^ p * (F u + ENNReal.ofReal ε ^ p) ∂haar1 := by
        apply lintegral_mono
        intro u
        have hh : ‖Q.eval (boundaryPoint u)‖ₑ ≤
            ‖windowPeak t ξ (boundaryPoint u) L‖ₑ + ENNReal.ofReal ε := by
          calc
            _ = ‖windowPeak t ξ (boundaryPoint u) L +
                (Q.eval (boundaryPoint u) - windowPeak t ξ (boundaryPoint u) L)‖ₑ := by
                  rw [add_sub, add_comm, add_sub_cancel_right]
            _ ≤ ‖windowPeak t ξ (boundaryPoint u) L‖ₑ +
                ‖Q.eval (boundaryPoint u) - windowPeak t ξ (boundaryPoint u) L‖ₑ := eNorm_add_le _ _
            _ ≤ _ := add_le_add le_rfl (by
              rw [← ofReal_norm, norm_sub_rev]
              exact ENNReal.ofReal_le_ofReal (he _ (Circle.norm_coe _).le))
        exact (ENNReal.rpow_le_rpow hh hp.le).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hm, lintegral_const, measure_univ, mul_one]
        refine (mul_le_mul' le_rfl (add_le_add (hj a t ht ht1) hεp)).trans_eq ?_
        change _ = (2 : ℝ≥0∞) ^ p * (J + 1) * ENNReal.ofReal t
        rw [mul_assoc, add_mul, one_mul]

set_option maxHeartbeats 600000 in
theorem product_origin_peak_polynomial {d : ℕ} {p : ℝ} (hp : 0 < p)
    {c K : ℝ≥0∞} (hpoly : ∀ z ∈ unitDisc, ∃ Q : Polynomial ℂ, c ≤ ‖Q.eval z‖ₑ ^ p ∧
      (∫⁻ u, ‖Q.eval (boundaryPoint u)‖ₑ ^ p ∂haar1) ≤ K * ENNReal.ofReal (1 - ‖z‖))
    (w : Fin d → ℂ) (hw : w ∈ polydisc d) :
    ∃ Q : MvPolynomial (Fin d) ℂ, c ^ d ≤ ‖MvPolynomial.eval w Q‖ₑ ^ p ∧
      polyHardy p (fun z => MvPolynomial.eval z Q) ≤ K ^ d * ∏ j, ENNReal.ofReal (1 - ‖w j‖) := by
  choose P hP hB using fun j : Fin d => hpoly (w j) (hw j)
  let R := fun j => (P j).eval₂ MvPolynomial.C (MvPolynomial.X j)
  let Q := ∏ j, R j
  have he (z : Fin d → ℂ) (j : Fin d) :
      MvPolynomial.eval z (R j) = (P j).eval (z j) := by
    have hC : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℂ := by
      ext x
      exact MvPolynomial.eval_C x
    simp only [R, Polynomial.hom_eval₂, MvPolynomial.eval_X, hC, Polynomial.eval₂_id]
  have heval (z : Fin d → ℂ) : ‖MvPolynomial.eval z Q‖ₑ ^ p =
      ∏ j, ‖(P j).eval (z j)‖ₑ ^ p := by
    dsimp only [Q]
    rw [← ofReal_norm, map_prod, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _),
      ENNReal.prod_rpow_of_nonneg hp.le]
    simp only [he, ofReal_norm]
  refine ⟨Q, ?_, ?_⟩
  · rw [heval]
    have h := Finset.prod_le_prod' (s := (Finset.univ : Finset (Fin d))) (fun j _ => hP j)
    simpa only [Finset.prod_const, card_univ, Fintype.card_fin] using h
  · have hQ := differentiable_mvPolynomial_eval Q
    rw [hardy_closed_boundary hQ.differentiableOn hQ.continuous.continuousOn hp]
    simp_rw [ray_one_eq_boundaryValues, heval]
    let X := fun (j : Fin d) u => ‖(P j).eval (boundaryPoint u)‖ₑ ^ p
    have hX (j : Fin d) : Measurable (X j) :=
      (((P j).continuous.comp (fourier (T := (1 : ℝ)) 1).continuous).measurable.eNorm).pow_const _
    have hin := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin d => haar1) (X := X)
      (fun j => (hX j).aemeasurable)
    change (∫⁻ u, ∏ j, X j (u j) ∂Measure.pi (fun _ : Fin d => haar1)) ≤ _
    rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun j (u : Torus d) => X j (u j)) hin (fun j => (hX j).comp (measurable_pi_apply j))]
    have hm (j : Fin d) : MeasurePreserving (fun u : Torus d => u j) (torusMeasure d) haar1 :=
      measurePreserving_eval (fun _ : Fin d => haar1) j
    have hJ (j : Fin d) : (∫⁻ u : Torus d, X j (u j) ∂torusMeasure d) ≤ K * ENNReal.ofReal (1 - ‖w j‖) := by
      rw [← lintegral_map (hX j) (hm j).measurable, (hm j).map_eq]
      exact hB j
    refine (Finset.prod_le_prod' (fun j _ => hJ j)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]

theorem arcFamilyPower_one_polynomial {d : ℕ} {p : ℝ} (hp : 0 < p) (a t : ℝ) (ht : t ≤ 1)
    (Q : MvPolynomial (Fin d) ℂ) :
    arcFamilyPower ((torusMeasure d).map boundaryValues) p
        (fun _ : Fin 1 => circleArc a t) (fun _ w => MvPolynomial.eval w Q) ≤
      ENNReal.ofReal t * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  let ν := (torusMeasure d).map boundaryValues
  let I := circleArc a t
  let f : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w Q
  have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval Q
  have hm : Measurable (fun w => ‖f w‖ₑ ^ p) := hf.continuous.measurable.eNorm.pow_const _
  have he (w : Fin d → ℂ) (x : Circle1) :
      (∑ i : Fin 1, I.indicator (fun _ => ‖f w‖ₑ ^ 2) x) ^ (p / 2) =
        I.indicator (fun _ => ‖f w‖ₑ ^ p) x := by
    rw [Fin.sum_univ_one]
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]
    · simp [hx, ENNReal.zero_rpow_of_pos (half_pos hp)]
  have hI : haar1 I ≠ ∞ := measure_ne_top _ _
  have hbd : (∫⁻ w, ‖f w‖ₑ ^ p ∂ν) = polyHardy p f := by
    rw [lintegral_map hm (measurable_boundaryValues d)]
    simpa only [ray_one_eq_boundaryValues] using (hardy_closed_boundary hf.differentiableOn hf.continuous.continuousOn hp).symm
  change (∫⁻ w, ∫⁻ x, (∑ _ : Fin 1, I.indicator (fun _ => ‖f w‖ₑ ^ 2) x) ^ (p / 2) ∂haar1 ∂ν) ≤ _
  have hinner (w : Fin d → ℂ) :
      (∫⁻ x, (∑ _ : Fin 1, I.indicator (fun _ => ‖f w‖ₑ ^ 2) x) ^ (p / 2) ∂haar1) =
        haar1 I * ‖f w‖ₑ ^ p := by
    simp_rw [he]
    rw [lintegral_indicator (show MeasurableSet I from measurable_circleArc a t),
      lintegral_const, Measure.restrict_apply_univ, mul_comm]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ hI, hbd]
  exact mul_le_mul' (haar1_circleArc_le_length a ht) le_rfl

theorem vectorHardy_one_eq {m : ℕ} {p : ℝ} (hp : 0 ≤ p) (f : (Fin m → ℂ) → ℂ) :
    vectorHardy p (fun _ : Fin 1 => f) = polyHardy p f := by
  unfold vectorHardy polyHardy
  apply iSup_congr
  intro r
  unfold vectorPower atRadius variance
  simp only [Fin.sum_univ_one, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul,
    show (2 : ℝ) * (p / 2) = p by ring]

set_option maxHeartbeats 1100000 in
theorem origin_window_test_controls_boundary_distance {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {m : ℕ}
      {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
      (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
      {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
      (ht : ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))),
      let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p 1
      A ≠ ∞ → (∏ j, ENNReal.ofReal (1 - ‖Φ 0 j‖))⁻¹ ≤ C * A := by
  let r : ℝ := min (1 / 2) (p / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hrp : r < p := (min_le_right _ _).trans_lt (half_lt_self hp)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let L := Nat.floor (1 / r) + 2
  have hL : 1 < (L : ℝ) * r := by
    apply (div_lt_iff₀ hr).mp
    have h := Nat.lt_floor_add_one (1 / r)
    dsimp [L]
    push_cast
    linarith
  obtain ⟨c, K₁, hc, hcfin, hK₁, hpoly⟩ := approximating_origin_peaks hr hrp hr1 L hL
  obtain ⟨K₂, hK₂, hout⟩ := polynomialWindowPeak_pout_uniform (d := d) hr hrp hr1 L
  let q : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-((L : ℝ) * r - 1)))
  let B : ℝ≥0∞ := ∑' k : ℕ, q ^ k
  have hq : q < 1 := by
    dsimp [q]
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hB : B ≠ ∞ := by
    dsimp [B]
    rw [ENNReal.tsum_geometric q]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  let c₀ := ENNReal.ofReal ((1 / 2 : ℝ) ^ L) ^ p * c ^ d
  have hc₀ : c₀ ≠ 0 := by
    dsimp [c₀]
    exact mul_ne_zero (ENNReal.rpow_pos (by positivity) ENNReal.ofReal_ne_top).ne' (pow_ne_zero _ hc.ne')
  have hc₀fin : c₀ ≠ ∞ := by
    dsimp [c₀]
    exact ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top hcfin)
  let K₀ := khLow p * khHigh ⌈p / 2⌉₊ * K₂ ^ (p / r) * B ^ (p / r) * K₁ ^ d
  have hK₀ : K₀ ≠ ∞ := by
    unfold K₀ khLow khHigh
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)) (ENNReal.pow_ne_top hK₁)
  let C := c₀⁻¹ * K₀
  refine ⟨C, ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc₀) hK₀, ?_⟩
  intro m Φ hd hΦ W σ hσ ht A hA
  let b := Φ 0
  have hb : b ∈ polydisc (d + 1) := hΦ (fun j => by simp)
  let j : Fin (d + 1) := 0
  let μ := (torusMeasure m).map W
  let u : ℂ := b j
  let v := j.removeNth b
  let t := 1 - ‖u‖
  let a := discAngle u
  have ht0 : 0 < t := sub_pos.mpr (hb j)
  have ht1 : t ≤ 1 := sub_le_self _ (norm_nonneg _)
  have hv : v ∈ polydisc d := fun k => hb (j.succAbove k)
  obtain ⟨Q, hQ₀, hQ₁⟩ := product_origin_peak_polynomial hp hpoly v hv
  let A₁ := fun s => oneCoordinateTestPowerConstant μ p s j
  have hA₁ : A₁ 1 ≤ A := le_iSup (oneCoordinateTestPowerConstant μ p 1) j
  have hAfin : A₁ 1 ≠ ∞ := ne_top_of_le_ne_top hA hA₁
  obtain ⟨_, hμ, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  obtain ⟨M, hM⟩ := discWindowTestBound_of_lt_top μ j hAfin
  let a' : Fin 1 → ℝ := fun _ => a
  let t' : Fin 1 → ℝ := fun _ => t
  let Q' : Fin 1 → MvPolynomial (Fin d) ℂ := fun _ => Q
  let f := polynomialWindowPeak j a t L Q
  let F := fun _ : Fin 1 => f
  have hfc : ContinuousOn f (closedPolydisc (d + 1)) :=
    polynomialWindowPeak_continuousOn j ht0 ht1 L Q
  have hfd : DifferentiableOn ℂ f (polydisc (d + 1)) :=
    polynomialWindowPeak_differentiableOn j ht0 ht1 L Q
  have hV := (vector_hardy_pushforward_closed_tests hp hd hΦ hσ ht F (fun _ => hfc) (fun _ => hfd)).2
  let V := vectorPower μ p (fun w i => F i w)
  have hfineq : ‖f b‖ₑ ^ p ≤ khLow p * khHigh ⌈p / 2⌉₊ * V := by
    change ‖(f ∘ Φ) 0‖ₑ ^ p ≤ _
    refine (eval_zero_le_polyHardy hp.le (hfd.comp hd hΦ)).trans ?_
    simpa only [F, V, vectorHardy_one_eq hp.le] using hV
  have hlo : c₀ ≤ ‖f b‖ₑ ^ p := by
    have hl := windowPeak_near_origin_value (hb j) L
    have hpk : ENNReal.ofReal ((1 / 2 : ℝ) ^ L) ^ p ≤
        ‖windowPeak t (boundaryPoint (a : Circle1)) u L‖ₑ ^ p := by
      rw [← ofReal_norm]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hl) hp.le
    rw [show f b = windowPeak t (boundaryPoint (a : Circle1)) u L * MvPolynomial.eval v Q from rfl,
      eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    exact mul_le_mul' hpk hQ₀
  let E := arcFamilyPower ((torusMeasure d).map boundaryValues) p
    (fun i => circleArc (a' i) (t' i)) (fun i w => MvPolynomial.eval w (Q' i))
  have hArc : E ≤ ENNReal.ofReal t * polyHardy p (fun w => MvPolynomial.eval w Q) :=
    arcFamilyPower_one_polynomial hp a t ht1 Q
  have hVp : V ^ (r / p) ≤ K₂ * E ^ (r / p) * (B * A ^ (r / p)) := by
    have h := hout μ hμ j ⟨M, hM⟩ 1 1 a' t' Q' (fun _ => ⟨ht0, ht1, ht1⟩)
    have hsum : (∑' k : ℕ, q ^ k * (A₁ (min ((2 : ℝ) ^ k * 1) 1)) ^ (r / p)) ≤
        B * A ^ (r / p) := by
      rw [← ENNReal.tsum_mul_right]
      apply ENNReal.tsum_le_tsum
      intro k
      rw [mul_one, min_eq_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ k)]
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hA₁ (by positivity))
    exact h.trans (mul_le_mul' le_rfl hsum)
  have hVr := ENNReal.rpow_le_rpow hVp (show 0 ≤ p / r by positivity)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ p / r by positivity),
    ← ENNReal.rpow_mul, show (r / p) * (p / r) = 1 by field_simp, ENNReal.rpow_one] at hVr
  let Δ := ∏ k, ENNReal.ofReal (1 - ‖b k‖)
  have hΔ0 : Δ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun k _ => (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hb k))).ne'
  have hΔfin : Δ ≠ ∞ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hΔ : Δ = ENNReal.ofReal t * ∏ k, ENNReal.ofReal (1 - ‖v k‖) := by
    unfold Δ
    rw [Fin.prod_univ_succ]
    rfl
  have hC₀ : c₀ ≤ K₀ * A * Δ := by
    refine (hlo.trans (hfineq.trans (mul_le_mul' le_rfl hVr))).trans ?_
    have hE : E ≤ ENNReal.ofReal t * (K₁ ^ d * ∏ k, ENNReal.ofReal (1 - ‖v k‖)) :=
      hArc.trans (mul_le_mul' le_rfl hQ₁)
    rw [hΔ]
    exact (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hE) le_rfl)).trans_eq (by dsimp [K₀]; ac_rfl)
  change Δ⁻¹ ≤ C * A
  have hmul := mul_le_mul' (le_refl (c₀⁻¹ * Δ⁻¹)) hC₀
  have hleft : (c₀⁻¹ * Δ⁻¹) * c₀ = Δ⁻¹ := by
    rw [mul_right_comm, ENNReal.inv_mul_cancel hc₀ hc₀fin, one_mul]
  have hright : (c₀⁻¹ * Δ⁻¹) * (K₀ * A * Δ) = C * A := by
    calc
      _ = (c₀⁻¹ * K₀ * A) * (Δ⁻¹ * Δ) := by ac_rfl
      _ = C * A := by rw [ENNReal.inv_mul_cancel hΔ0 hΔfin, mul_one]
  rwa [hleft, hright] at hmul

set_option maxHeartbeats 650000 in
theorem origin_eval_le_oneCoordinate_test {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {m : ℕ}
      {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
      (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
      {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
      (ht : ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))),
      let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p 1
      A ≠ ∞ → ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
        ‖MvPolynomial.eval (Φ 0) Q‖ₑ ^ p ≤ C * A * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  obtain ⟨K, hK, hmargin⟩ := origin_window_test_controls_boundary_distance (d := d) hp
  let C := (16 : ℝ≥0∞) ^ (d + 1) * K
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hK
  refine ⟨C, hC, ?_⟩
  intro m Φ hd hΦ W σ hσ ht A hA Q
  let b := Φ 0
  have hb : b ∈ polydisc (d + 1) := hΦ (fun _ => by simp)
  let Δ := ∏ j, ENNReal.ofReal (1 - ‖b j‖)
  have hmargin' : Δ⁻¹ ≤ K * A := hmargin hd hΦ hσ ht hA
  have hp₀ := polydisc_point_eval_sharp hp (differentiable_mvPolynomial_eval Q).differentiableOn hb
  have he : (∏ j, ENNReal.ofReal (16 / (1 - ‖b j‖))) = (16 : ℝ≥0∞) ^ (d + 1) * Δ⁻¹ := by
    have hterm (j : Fin (d + 1)) :
        ENNReal.ofReal (16 / (1 - ‖b j‖)) = (16 : ℝ≥0∞) * (ENNReal.ofReal (1 - ‖b j‖))⁻¹ := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hb j))]
      norm_num
    have hinv : Δ⁻¹ = ∏ j, (ENNReal.ofReal (1 - ‖b j‖))⁻¹ := by
      unfold Δ
      exact ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr ENNReal.ofReal_ne_top)
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin, hinv]
  rw [he] at hp₀
  exact hp₀.trans ((mul_le_mul' (mul_le_mul' le_rfl hmargin') le_rfl).trans_eq (by dsimp [C]; ac_rfl))

theorem polynomial_comp_uniform_of_A1 {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
        DifferentiableOn ℂ Φ (polydisc m) → Set.MapsTo Φ (polydisc m) (polydisc (d + 1)) →
        ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ},
          Filter.Tendsto σ Filter.atTop Filter.atTop →
          (∀ᵐ u ∂torusMeasure m, Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n))))
            Filter.atTop (nhds (W u))) →
          (∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1)) →
          oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 ≠ ⊤ →
          ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
            polyHardy p (fun z => MvPolynomial.eval (Φ z) F) ≤
              C * oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 *
                polyHardy p (fun w => MvPolynomial.eval w F) := by
  obtain ⟨C,D,hC,hD,h⟩ := boundedness_of_A1_area_uniform (d := d) hp
  obtain ⟨K,hK,hO⟩ := origin_eval_le_oneCoordinate_test (d := d) hp
  refine ⟨C * (K + D), ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hK,hD⟩), ?_⟩
  intro m Φ hd hΦ W σ hσ ht hμ hA F
  apply (h hd hΦ hσ ht hμ hA F).trans
  have ho := hO hd hΦ hσ ht hA F
  let A := oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1
  let H := polyHardy p (fun w => MvPolynomial.eval w F)
  apply le_trans (b := C * (K * A * H + D * A * H))
  · exact mul_le_mul_of_nonneg_left (add_le_add ho le_rfl) zero_le
  · change _ ≤ C * (K + D) * A * H
    exact le_of_eq (by ring)

end

end PolydiscLean
