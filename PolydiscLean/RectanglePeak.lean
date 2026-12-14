import PolydiscLean.TheoremTailComplete
open MeasureTheory Filter Set AddCircle Metric Finset
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem rectangle_peak_polynomial {p : ℝ} (hp : 0 < p) :
    ∃ c K : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ a t : ℝ, 0 < t → t ≤ 1 → ∃ Q : Polynomial ℂ,
        (∀ z ∈ discWindow a t, ‖z‖ ≤ 1 → c ≤ ‖Q.eval z‖ₑ ^ p) ∧
        (∫⁻ u, ‖Q.eval (boundaryPoint u)‖ₑ ^ p ∂haar1) ≤ K * ENNReal.ofReal t := by
  let r := min (1/2 : ℝ) (p/2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hrp : r < p := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hp)
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  obtain ⟨L,hL'⟩ := exists_nat_gt (1/r)
  have hL := (div_lt_iff₀ hr).mp hL'
  obtain ⟨J, hJ, hj⟩ := windowPeak_boundary_power_le_length hr hrp hr1 L hL
  let b : ℝ := (1 / (1 + (1 + Real.pi))) ^ L / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < ENNReal.ofReal b ^ p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hb) ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal b ^ p, (2 : ℝ≥0∞) ^ p * (J + 1), hc, by finiteness,
    ENNReal.mul_ne_top (by finiteness) (ENNReal.add_ne_top.mpr ⟨hJ, ENNReal.one_ne_top⟩), ?_⟩
  intro a t ht ht1
  let ξ := boundaryPoint (a : Circle1)
  have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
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
  · intro z hz hz1
    have hpeak := peak_lower ht ht1 (by positivity : 0 < 1 + Real.pi) hξ hz1
      (discWindow_chord ht1 hz) L
    have hnorm : b ≤ ‖Q.eval z‖ := by
      have htri : ‖windowPeak t ξ z L‖ ≤ ‖windowPeak t ξ z L - Q.eval z‖ + ‖Q.eval z‖ := by
        convert norm_add_le (windowPeak t ξ z L - Q.eval z) (Q.eval z) using 1 <;> simp
      have hsmall := (he z hz1).trans (min_le_left _ _)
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

theorem rectangle_peak_input {p : ℝ} (hp : 0 < p) :
    ∃ c K : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧ K ≠ ∞ ∧
      ∀ a t : ℝ, 0 < t → t ≤ 1 → ∃ Q : MvPolynomial (Fin 1) ℂ,
        (∀ z : Fin 1 → ℂ, z 0 ∈ discWindow a t → ‖z 0‖ ≤ 1 →
          c ≤ ‖MvPolynomial.eval z Q‖ₑ ^ p) ∧
        polyHardy p (fun w => MvPolynomial.eval w Q) ≤ K * ENNReal.ofReal t := by
  obtain ⟨c,K,hc,hcf,hK,H⟩ := rectangle_peak_polynomial hp
  refine ⟨c,K,hc,hcf,hK,?_⟩
  intro a t ht ht1
  obtain ⟨P,hP,hb⟩ := H a t ht ht1
  let Q : MvPolynomial (Fin 1) ℂ := P.eval₂ MvPolynomial.C (MvPolynomial.X 0)
  have he (z : Fin 1 → ℂ) : MvPolynomial.eval z Q = P.eval (z 0) := by
    have hC : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℂ := by
      ext x
      exact MvPolynomial.eval_C x
    simp only [Q, Polynomial.hom_eval₂, MvPolynomial.eval_X, hC, Polynomial.eval₂_id]
  refine ⟨Q,fun z hz hz1 => by rw [he]; exact hP _ hz hz1,?_⟩
  have hQ := differentiable_mvPolynomial_eval Q
  rw [hardy_closed_boundary hQ.differentiableOn hQ.continuous.continuousOn hp]
  simp_rw [ray_one_eq_boundaryValues, he]
  let X := fun u => ‖P.eval (boundaryPoint u)‖ₑ ^ p
  have hm : Measurable X :=
    ((P.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous).measurable.eNorm).pow_const _
  have hmp : MeasurePreserving (fun u : Torus 1 => u 0) (torusMeasure 1) haar1 :=
    measurePreserving_eval (fun _ : Fin 1 => haar1) 0
  change (∫⁻ u : Torus 1, X (u 0) ∂torusMeasure 1) ≤ _
  rw [← lintegral_map hm hmp.measurable, hmp.map_eq]
  exact hb

end
end PolydiscLean
