import PolydiscLean.TheoremTail

open MeasureTheory Filter Set Finset
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem polyHardy_tendsto_zero_pointwise {m : ℕ} {p : ℝ} (hp : 0 < p)
    {F : ℕ → (Fin m → ℂ) → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) (polydisc m))
    (h0 : Tendsto (fun n => polyHardy p (F n)) atTop (𝓝 0))
    {w : Fin m → ℂ} (hw : w ∈ polydisc m) :
    Tendsto (fun n => F n w) atTop (𝓝 0) := by
  let ρ := ‖w‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hw
  let B := ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * m))
  have hle (n : ℕ) : ‖F n w‖ₑ ^ p ≤ B * polyHardy p (F n) :=
    polydisc_point_eval hp hρ0 hρ1 (hF n) (norm_le_pi_norm w)
  have hlim : Tendsto (fun n => B * polyHardy p (F n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (ENNReal.continuous_const_mul (a := B) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h0
  have hpow : Tendsto (fun n => ‖F n w‖ₑ ^ p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle
  apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
  simpa only [Function.comp_def, ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using
    (ENNReal.continuous_rpow_const (y := p⁻¹)).continuousAt.tendsto.comp hpow

theorem coordinate_shift_polynomial_pointwise_null {d : ℕ} {p : ℝ} (hp : 0 < p)
    {Q : ℕ → MvPolynomial (Fin d) ℂ}
    (hQ : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ 1)
    (j : ℕ → Fin d) {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    Tendsto (fun n => MvPolynomial.eval w (MvPolynomial.X (j n) ^ n * Q n)) atTop (𝓝 0) := by
  let ρ := ‖w‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hw
  let B := ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * d))
  let M := (B ^ p⁻¹).toReal
  have he (n : ℕ) : ‖MvPolynomial.eval w (Q n)‖ ≤ M := by
    have hpt : ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ≤ B :=
      (polydisc_point_eval hp hρ0 hρ1 (differentiable_mvPolynomial_eval (Q n)).differentiableOn
        (norm_le_pi_norm w)).trans (by simpa only [mul_one] using mul_le_mul' (le_refl B) (hQ n))
    have h := ENNReal.rpow_le_rpow hpt (inv_nonneg.mpr hp.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at h
    simpa only [M, toReal_eNorm] using ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) (by dsimp [B]; finiteness)) h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n => ρ ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [map_mul, map_pow, MvPolynomial.eval_X, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w _) _) (he n)
    (norm_nonneg _) (pow_nonneg hρ0 _)

def PolynomialActionCompact (m d : ℕ) (p : ℝ)
    (K : MvPolynomial (Fin d) ℂ → (Fin m → ℂ) → ℂ) : Prop :=
  ∀ P : ℕ → MvPolynomial (Fin d) ℂ,
    (∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ 1) →
    ∃ (ψ : ℕ → ℕ) (g : (Fin m → ℂ) → ℂ), StrictMono ψ ∧
      DifferentiableOn ℂ g (polydisc m) ∧ polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => K (P (ψ n)) z - g z)) atTop (𝓝 0)

set_option maxHeartbeats 600000 in
theorem compact_perturbation_bounds_locally_null_images {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin d → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {K : MvPolynomial (Fin d) ℂ → (Fin m → ℂ) → ℂ}
    (hK : PolynomialActionCompact m d p K)
    (hKd : ∀ P, DifferentiableOn ℂ (K P) (polydisc m))
    {C : ℝ≥0∞} (hC : ∀ P : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun w => MvPolynomial.eval w P) ≤ 1 →
        polyHardy p (fun z => MvPolynomial.eval (Φ z) P - K P z) ≤ C)
    {P : ℕ → MvPolynomial (Fin d) ℂ}
    (hP : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ 1)
    (hnull : ∀ w ∈ polydisc d, Tendsto (fun n => MvPolynomial.eval w (P n)) atTop (𝓝 0))
    {M b : ℝ≥0∞} (hM : M ≠ ∞)
    (hlower : ∀ n, b ≤ M * polyHardy p (fun z => MvPolynomial.eval (Φ z) (P n))) :
    b ≤ M * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p) * C) := by
  obtain ⟨ψ, g, hψ, hdg, _, hclose⟩ := hK P hP
  let F : ℕ → (Fin m → ℂ) → ℂ := fun n z => MvPolynomial.eval (Φ z) (P (ψ n))
  let G : ℕ → (Fin m → ℂ) → ℂ := fun n => K (P (ψ n))
  let D : ℝ≥0∞ := (2 : ℝ≥0∞) ^ p
  have hD : D ≠ ∞ := by dsimp [D]; finiteness
  have hfd (n : ℕ) : DifferentiableOn ℂ (F n) (polydisc m) :=
    (differentiable_mvPolynomial_eval (P (ψ n))).comp_differentiableOn hd
  have hg : polyHardy p g ≤ C := by
    have ht (w : Fin m → ℂ) (hw : w ∈ polydisc m) :
        Tendsto (fun n => G n w - g w) atTop (𝓝 0) :=
      polyHardy_tendsto_zero_pointwise hp (fun n => (hKd (P (ψ n))).sub hdg) hclose hw
    have hpt (w : Fin m → ℂ) (hw : w ∈ polydisc m) :
        Tendsto (fun n => F n w - G n w) atTop (𝓝 (-g w)) := by
      have hG : Tendsto (fun n => G n w) atTop (𝓝 (g w)) := by
        simpa only [sub_add_cancel, zero_add] using (ht w hw).add (tendsto_const_nhds (x := g w))
      simpa only [Function.comp_def, F, zero_sub] using ((hnull _ (hΦ hw)).comp hψ.tendsto_atTop).sub hG
    have hneg := polyHardy_le_of_pointwise_limit
      (fun n => (hfd n).continuousOn.sub (hKd (P (ψ n))).continuousOn)
      hpt (Eventually.of_forall fun n => hC (P (ψ n)) (hP (ψ n)))
    simpa only [polyHardy, eNorm_neg] using hneg
  let E : ℕ → ℝ≥0∞ := fun n => polyHardy p (fun z => G n z - g z)
  have hbnd (n : ℕ) : polyHardy p (F n) ≤ D * (C + D * (E n + C)) := by
    have hG : polyHardy p (G n) ≤ D * (E n + C) := by
      have he : G n = (fun z => (G n z - g z) + g z) := by ext z; simp
      have hc : ContinuousOn (fun z => G n z - g z) (polydisc m) :=
        (hKd (P (ψ n))).continuousOn.sub hdg.continuousOn
      exact he.symm ▸ (polyHardy_add_le_two_rpow hp hc).trans (mul_le_mul' le_rfl (add_le_add le_rfl hg))
    have he : F n = (fun z => (F n z - G n z) + G n z) := by ext z; simp
    have hc : ContinuousOn (fun z => F n z - G n z) (polydisc m) :=
      (hfd n).continuousOn.sub (hKd (P (ψ n))).continuousOn
    exact he.symm ▸ (polyHardy_add_le_two_rpow hp hc).trans
      (mul_le_mul' le_rfl (add_le_add (hC (P (ψ n)) (hP (ψ n))) hG))
  have hE : Tendsto E atTop (𝓝 0) := hclose
  have ht₁ : Tendsto (fun n => D * (E n + C)) atTop (𝓝 (D * C)) := by
    simpa only [Function.comp_def, zero_add] using
      (ENNReal.continuous_const_mul hD).continuousAt.tendsto.comp (hE.add tendsto_const_nhds)
  have ht₂ : Tendsto (fun n => D * (C + D * (E n + C))) atTop (𝓝 (D * (C + D * C))) := by
    exact (ENNReal.continuous_const_mul hD).continuousAt.tendsto.comp (tendsto_const_nhds.add ht₁)
  have hle : b ≤ M * (D * (C + D * C)) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((ENNReal.continuous_const_mul hM).continuousAt.tendsto.comp ht₂)
      (fun n => (hlower (ψ n)).trans (mul_le_mul' le_rfl (hbnd n)))
  simpa only [D, mul_assoc, add_mul, one_mul] using hle

theorem radii_double_pow_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ (radii (2 * n)).val ^ n := by
  have h0 : -1 ≤ (radii (2 * n)).val := (by norm_num : (-1 : ℝ) ≤ 0).trans (radii _).property.1.le
  refine le_trans ?_ (one_add_mul_sub_le_pow h0 n)
  change (1 / 2 : ℝ) ≤ 1 + (n : ℝ) * ((1 - 1 / (↑(2 * n) + 2)) - 1)
  push_cast
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  field_simp [hden.ne']
  linarith [Nat.cast_nonneg (α := ℝ) n]

set_option maxHeartbeats 700000 in
theorem polynomialCollarPower_limit_le_compact_distance {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {K : MvPolynomial (Fin (d + 1)) ℂ → (Fin m → ℂ) → ℂ}
    (hK : PolynomialActionCompact m (d + 1) p K)
    (hKd : ∀ P, DifferentiableOn ℂ (K P) (polydisc m))
    {C : ℝ≥0∞} (hC : ∀ P : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun w => MvPolynomial.eval w P) ≤ 1 →
        polyHardy p (fun z => MvPolynomial.eval (Φ z) P - K P z) ≤ C) :
    (⨅ n, polynomialCollarPower ((torusMeasure m).map W) p (radii n).val) ≤
      (((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p) * C)) /
        (ENNReal.ofReal (1 / 2)) ^ p := by
  let μ := (torusMeasure m).map W
  let L := ⨅ n, polynomialCollarPower μ p (radii n).val
  let α := (ENNReal.ofReal (1 / 2)) ^ p
  let B := (((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p) * C))
  change L ≤ B / α
  have hα0 : α ≠ 0 := (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  have hαfin : α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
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
  have hC' : α * b ≤ B :=
    compact_perturbation_bounds_locally_null_images hp hd hΦ hK hKd hC hP
      (fun _ hw => coordinate_shift_polynomial_pointwise_null hp hQ j hw)
      (by finiteness) hlow
  exact (not_lt_of_ge ((ENNReal.le_div_iff_mul_le (Or.inl hα0) (Or.inl hαfin)).mpr (by simpa only [mul_comm] using hC'))) hb₁

end

end PolydiscLean
