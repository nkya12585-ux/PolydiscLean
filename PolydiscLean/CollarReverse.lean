import PolydiscLean.CollarPartial
import PolydiscLean.AnalyticEssentialPower
import PolydiscLean.TheoremAllCompactSufficiency
open MeasureTheory Filter Set Finset
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem shift_grid_null {d : ℕ} {p : ℝ} (hp : 0 < p)
    {Q : ℕ → MvPolynomial (Fin d) ℂ}
    (hQ : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ 1)
    (j : ℕ → Fin d) :
    LocallyNullPolynomials (fun n => MvPolynomial.X (j n) ^ n * Q n) := by
  intro ρ hρ0 hρ1
  let B := ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * d))
  let M := (B ^ p⁻¹).toReal
  have he (n : ℕ) (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ ≤ ρ) : ‖MvPolynomial.eval w (Q n)‖ ≤ M := by
    have hpt : ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ≤ B :=
      (polydisc_point_eval hp hρ0 hρ1 (differentiable_mvPolynomial_eval (Q n)).differentiableOn
        hw).trans (by simpa only [mul_one] using mul_le_mul' (le_refl B) (hQ n))
    have h := ENNReal.rpow_le_rpow hpt (inv_nonneg.mpr hp.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at h
    simpa only [M, toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) (by dsimp [B]; finiteness)) h
  have ht : Tendsto (fun n => ρ ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul tendsto_const_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn
  intro w hw
  rw [dist_zero_left, map_mul, map_pow, MvPolynomial.eval_X, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw (j n)) _)
    (he n w hw) (norm_nonneg _) (pow_nonneg hρ0 _)) hn

set_option maxHeartbeats 800000 in
theorem collar_reverse_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ G : ℝ≥0∞, G ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    oneCoordinateTestPowerConstantTotal μ p 1 ≠ ∞ →
    (⨅ n, polynomialCollarPower μ p (radii n).val) ≤
      G * ⨅ n, oneCoordinateTestPowerConstantTotal
        (μ.restrict (polydiscCollar (d+1) (radii n).val)) p 1 := by
  classical
  obtain ⟨K,H,hK,hH,hpartial⟩ := collar_partial_eventually (d := d) hp
  let c : ℝ := 8 * (Real.pi + 1)
  obtain ⟨C,hC,HC⟩ := eq_area hp (show 7 ≤ c by dsimp [c]; linarith [Real.pi_pos])
  let D := ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2)
  have hD : D ≠ ∞ := by unfold D; finiteness
  let N : ℝ≥0∞ := ↑(d+1 : ℕ)
  have hN : N ≠ ∞ := by unfold N; finiteness
  let α := (ENNReal.ofReal (1 / 2)) ^ p
  have hα0 : α ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  have hαfin : α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  let G := (N * (C * (D * (N * K)))) / α
  have hG : G ≠ ∞ := by unfold G; rw [div_eq_mul_inv]; finiteness
  refine ⟨G,hG,?_⟩
  intro m Φ hd hΦ W σ hσ ht μ hA
  let L := ⨅ n, polynomialCollarPower μ p (radii n).val
  have hlim := tendsto_atTop_iInf ((collar_testPower_antitone μ p).comp_monotone radii_mono)
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := L))
    ((ENNReal.continuous_const_mul hG).continuousAt.tendsto.comp hlim) ?_
  intro k
  let A := oneCoordinateTestPowerConstantTotal (μ.restrict
    (polydiscCollar (d+1) (radii k).val)) p 1
  let B := N * (C * (D * (N * (K * A))))
  change L ≤ G * A
  rw [show G * A = B / α by unfold G B; rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl]
  by_contra! h
  obtain ⟨b, hb₁, hb₂⟩ := exists_between h
  let t := fun n : ℕ => (radii (2 * n)).val
  have hq (n : ℕ) : ∃ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1 ∧
      b < ∫⁻ w in polydiscCollar (d + 1) (t n), ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ := by
    have hL : L ≤ polynomialCollarPower μ p (t n) :=
      iInf_le (fun k => polynomialCollarPower μ p (radii k).val) (2 * n)
    obtain ⟨P, hP⟩ := lt_iSup_iff.mp (hb₂.trans_le hL)
    exact ⟨P.val, P.property, hP⟩
  choose Q hQ hmass using hq
  let S := fun (n : ℕ) (j : Fin (d + 1)) => MvPolynomial.X j ^ n * Q n
  let J := fun (n : ℕ) (j : Fin (d + 1)) => polyHardy p (fun z => MvPolynomial.eval (Φ z) (S n j))
  obtain ⟨_, _, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have he (n : ℕ) (j : Fin (d + 1)) : J n j = ∫⁻ w, ‖MvPolynomial.eval w (S n j)‖ₑ ^ p ∂μ := by
    let f := fun w => MvPolynomial.eval w (S n j)
    have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval (S n j)
    exact hpush p hp f hf.continuous hf.differentiableOn
  have hl (n : ℕ) : α * b ≤ ∑ j, J n j := by
    simp_rw [he n]
    have hα : α ≤ (ENNReal.ofReal (t n ^ n)) ^ p :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (radii_double_pow_ge_half n)) hp.le
    exact (mul_le_mul' hα (hmass n).le).trans
      (polynomial_collar_integral_coordinate_shift μ hp.le (radii _).property.1.le n (Q n))
  have hex (n : ℕ) : ∃ j, ∀ k, J n k ≤ J n j := by
    obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (J n) Finset.univ_nonempty
    exact ⟨j, fun k => hmax k (mem_univ k)⟩
  choose j hj using hex
  let P := fun n => S n (j n)
  have hP (n : ℕ) : polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ 1 :=
    (polynomial_coordinate_shift_hardy_le hp.le (j n) n (Q n)).trans (hQ n)
  have hlow (n : ℕ) : α * b ≤ (((d + 1 : ℕ) : ℝ≥0∞)) *
      polyHardy p (fun z => MvPolynomial.eval (Φ z) (P n)) := by
    refine (hl n).trans ((Finset.sum_le_sum fun k _ => hj n k).trans_eq ?_)
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, P, J]
  have hnull : LocallyNullPolynomials P := shift_grid_null hp hQ j
  let F := fun n z => MvPolynomial.eval (Φ z) (P n)
  have h₀ : Tendsto (fun n => ‖F n 0‖ₑ ^ p) atTop (𝓝 0) :=
    tendsto_enorm_rpow_zero hp (locallyNullPolynomials_point hnull (Φ 0)
      (hΦ (show (0 : Fin m → ℂ) ∈ polydisc m from fun i => by simp)))
  have hbound (ε : ℝ≥0∞) (hε : 0 < ε) :
      α * b ≤ N * (C * (ε + D * (N * (K*A + H*ε)))) := by
    have hall := hpartial hd hΦ hσ ht hA _ (radii k).property.1.le (radii k).property.2
      P hnull 1 ENNReal.one_ne_top hP ε hε
    obtain ⟨n,hn,hj'⟩ := ((ENNReal.tendsto_nhds_zero.mp h₀ ε hε).and
      (Filter.eventually_all.mpr hall)).exists
    refine (hlow n).trans (mul_le_mul' le_rfl ((HC m (F n)
      ((differentiable_mvPolynomial_eval (P n)).comp_differentiableOn hd)).1.trans
        (mul_le_mul' le_rfl (add_le_add hn ?_))))
    refine (slicedArea_compPartialDerivative_bound hd hp (P n)).trans
      (mul_le_mul' le_rfl ((Finset.sum_le_sum (fun i _ => hj' i)).trans_eq ?_))
    simp only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, N, A, μ]
  have hC' : α * b ≤ B := by
    have hcont : Continuous (fun ε : ℝ≥0∞ => N * (C * (ε + D * (N * (K*A + H*ε))))) :=
      (ENNReal.continuous_const_mul hN).comp ((ENNReal.continuous_const_mul hC).comp
        (continuous_id.add ((ENNReal.continuous_const_mul hD).comp
          ((ENNReal.continuous_const_mul hN).comp
            (continuous_const.add (ENNReal.continuous_const_mul hH))))))
    have hu := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa only [mul_zero, add_zero, zero_add, B] using
      (ge_of_tendsto hu (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε))
  exact (not_lt_of_ge ((ENNReal.le_div_iff_mul_le (Or.inl hα0) (Or.inl hαfin)).mpr (by simpa only [mul_comm] using hC'))) hb₁
end
end PolydiscLean

