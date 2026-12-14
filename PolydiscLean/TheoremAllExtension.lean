import PolydiscLean.HolomorphicPolynomialApprox

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

theorem analyticOnNhd_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    AnalyticOnNhd ℂ (fun w : Fin d → ℂ => MvPolynomial.eval w P) univ := by
  intro x _
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using analyticAt_const (𝕜 := ℂ) (v := c) (x := x)
  | add P Q hP hQ =>
    have he : (fun w : Fin d → ℂ => MvPolynomial.eval w (P + Q)) =
        (fun w => MvPolynomial.eval w P) + (fun w => MvPolynomial.eval w Q) := by
      funext w
      exact map_add (MvPolynomial.eval w) P Q
    rw [he]
    exact hP.add hQ
  | mul_X P j hP =>
    have hcoord : AnalyticAt ℂ (fun w : Fin d → ℂ => w j) x :=
      (ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt x
    have he : (fun w : Fin d → ℂ => MvPolynomial.eval w (P * MvPolynomial.X j)) =
        (fun w => MvPolynomial.eval w P) * (fun w => w j) := by
      funext w
      change MvPolynomial.eval w (P * MvPolynomial.X j) = MvPolynomial.eval w P * w j
      rw [map_mul, MvPolynomial.eval_X]
    rw [he]
    exact hP.mul hcoord

theorem polyHardy_add_le_two_rpow {m : ℕ} {p : ℝ} (hp : 0 < p)
    {f g : (Fin m → ℂ) → ℂ} (hf : ContinuousOn f (polydisc m)) :
    polyHardy p (fun z => f z + g z) ≤ (2 : ℝ≥0∞) ^ p * (polyHardy p f + polyHardy p g) := by
  have hn : polyHardy p (fun z => -g z) = polyHardy p g := by
    simp only [polyHardy, eNorm_neg]
  simpa only [sub_neg_eq_add, hn] using polyHardy_sub_le hp (g := fun z => -g z) hf

theorem analytic_composition_approximated_by_polynomial_images {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0))
    {f : (Fin (d + 1) → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc (d + 1)))
    (hfu : polyHardy p f ≤ 1) :
    ∃ Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ,
      (∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ (2 : ℝ≥0∞) ^ p * 2) ∧
      Tendsto (fun n => polyHardy p (fun z => f (Φ z) - MvPolynomial.eval (Φ z) (Q n)))
        atTop (𝓝 0) := by
  obtain ⟨Q, hbound, hpoint⟩ := holomorphic_unit_polynomial_approx hp hf hfu
  obtain ⟨ψ, g, hψ, hdg, _, hconv⟩ :=
    compactness_of_lim_zero_of_bounded hp hd hΦ hσ ht hlim Q (by finiteness) hbound
  let F := fun n z => MvPolynomial.eval (Φ z) (Q (ψ n))
  have hF (n : ℕ) : ContinuousOn (F n) (polydisc m) :=
    ((differentiable_mvPolynomial_eval (Q (ψ n))).comp_differentiableOn hd).continuousOn
  have hzero : polyHardy p (fun z => f (Φ z) - g z) = 0 := by
    refine le_antisymm ?_ (by exact zero_le)
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    simp only [zero_add]
    apply polyHardy_le_of_pointwise_limit (F := fun n z => F n z - g z)
      (fun n => (hF n).sub hdg.continuousOn)
    · intro z hz
      exact ((hpoint _ (hΦ hz)).comp hψ.tendsto_atTop).sub tendsto_const_nhds
    · exact ENNReal.tendsto_nhds_zero.mp hconv ε (by exact_mod_cast hε)
  refine ⟨Q ∘ ψ, fun n => hbound (ψ n), ?_⟩
  have he (n : ℕ) : (fun z => f (Φ z) - F n z) =
      fun z => (f (Φ z) - g z) - (F n z - g z) := by ext z; ring
  have hb (n : ℕ) : polyHardy p (fun z => f (Φ z) - F n z) ≤
      (2 : ℝ≥0∞) ^ p * polyHardy p (fun z => F n z - g z) := by
    rw [he n]
    have hc : ContinuousOn (fun z => f (Φ z) - g z) (polydisc m) :=
      (hf.continuousOn.comp hd.continuousOn hΦ).sub hdg.continuousOn
    simpa only [hzero, zero_add] using
      polyHardy_sub_le hp (g := fun z => F n z - g z) hc
  have hT : Tendsto (fun n => (2 : ℝ≥0∞) ^ p * polyHardy p (fun z => F n z - g z))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, F] using
      (ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞) ^ p)
        (by finiteness)).continuousAt.tendsto.comp hconv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _ => zero_le) hb

def AnalyticHardyCompact (m d : ℕ) (p : ℝ) (Φ : (Fin m → ℂ) → (Fin d → ℂ)) : Prop :=
  ∀ f : ℕ → (Fin d → ℂ) → ℂ, (∀ n, AnalyticOnNhd ℂ (f n) (polydisc d)) →
    (∀ n, polyHardy p (f n) ≤ 1) →
    ∃ (φ : ℕ → ℕ) (g : (Fin m → ℂ) → ℂ), StrictMono φ ∧
      DifferentiableOn ℂ g (polydisc m) ∧ polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => f (φ n) (Φ z) - g z)) atTop (𝓝 0)

set_option maxHeartbeats 600000 in
theorem oneCoordinate_analytic_compact_iff {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    AnalyticHardyCompact m (d + 1) p Φ ↔
      Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
        (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hc
    apply necessity_compact_of_poly hp hd hΦ hσ ht
    intro Q hQ
    exact hc (fun n w => MvPolynomial.eval w (Q n))
      (fun n => (analyticOnNhd_mvPolynomial_eval (Q n)).mono (subset_univ _)) hQ
  · intro hlim f hf hfu
    let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
    have hε (n : ℕ) : 0 < ENNReal.ofReal (ε n) := ENNReal.ofReal_pos.mpr (by dsimp [ε]; positivity)
    have hq (n : ℕ) : ∃ Q : MvPolynomial (Fin (d + 1)) ℂ,
        polyHardy p (fun w => MvPolynomial.eval w Q) ≤ (2 : ℝ≥0∞) ^ p * 2 ∧
        polyHardy p (fun z => f n (Φ z) - MvPolynomial.eval (Φ z) Q) ≤ ENNReal.ofReal (ε n) := by
      obtain ⟨Q, hbound, hconv⟩ := analytic_composition_approximated_by_polynomial_images
        hp hd hΦ hσ ht hlim (hf n) (hfu n)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hconv _ (hε n))
      exact ⟨Q N, hbound N, hN N le_rfl⟩
    choose Q hQ hclose using hq
    obtain ⟨ψ, g, hψ, hdg, hfin, hconv⟩ :=
      compactness_of_lim_zero_of_bounded hp hd hΦ hσ ht hlim Q (by finiteness) hQ
    refine ⟨ψ, g, hψ, hdg, hfin, ?_⟩
    have hε0 : Tendsto (fun n => ENNReal.ofReal (ε (ψ n))) atTop (𝓝 0) := by
      have h : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h.comp hψ.tendsto_atTop)
    have hup : Tendsto (fun n => (2 : ℝ≥0∞) ^ p *
        (ENNReal.ofReal (ε (ψ n)) + polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q (ψ n)) - g z)))
        atTop (𝓝 0) := by
      have hM := ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞) ^ p) (by finiteness)
      simpa only [Function.comp_def, add_zero, mul_zero] using
        hM.continuousAt.tendsto.comp (hε0.add hconv)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => zero_le) ?_
    intro n
    have he : (fun z => f (ψ n) (Φ z) - g z) =
        fun z => (f (ψ n) (Φ z) - MvPolynomial.eval (Φ z) (Q (ψ n))) +
          (MvPolynomial.eval (Φ z) (Q (ψ n)) - g z) := by ext z; ring
    dsimp only
    rw [he]
    have hc : ContinuousOn (fun z => f (ψ n) (Φ z) - MvPolynomial.eval (Φ z) (Q (ψ n))) (polydisc m) :=
      ((hf (ψ n)).continuousOn.comp hd.continuousOn hΦ).sub
        ((differentiable_mvPolynomial_eval (Q (ψ n))).comp_differentiableOn hd).continuousOn
    let F : (Fin m → ℂ) → ℂ := fun z => f (ψ n) (Φ z) - MvPolynomial.eval (Φ z) (Q (ψ n))
    let G : (Fin m → ℂ) → ℂ := fun z => MvPolynomial.eval (Φ z) (Q (ψ n)) - g z
    change polyHardy p (fun z => F z + G z) ≤ (2 : ℝ≥0∞) ^ p * (ENNReal.ofReal (ε (ψ n)) + polyHardy p G)
    exact (polyHardy_add_le_two_rpow (f := F) (g := G) hp hc).trans
      (mul_le_mul' le_rfl (add_le_add (hclose (ψ n)) le_rfl))

set_option maxHeartbeats 900000 in
theorem oneCoordinate_analytic_bounded_iff {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p
    (A 1 ≠ ∞ ↔ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : (Fin (d + 1) → ℂ) → ℂ,
      AnalyticOnNhd ℂ f (polydisc (d + 1)) → polyHardy p (f ∘ Φ) ≤ C * polyHardy p f) ∧
    (A 1 ≠ ∞ ↔ ∃ s : ℝ, 0 < s ∧ A s ≠ ∞) := by
  intro A
  obtain ⟨hpoly, hscale⟩ := oneCoordinate_polynomial_bounded_iff hp hd hΦ hσ ht
  refine ⟨⟨?_, ?_⟩, hscale⟩
  · intro ha
    obtain ⟨C, hC, htest⟩ := hpoly.mp ha
    exact ⟨C, hC, fun _ hf => polyHardy_comp_le_of_analytic hp hd.continuousOn hΦ hC htest hf⟩
  · rintro ⟨C, hC, htest⟩
    apply hpoly.mpr
    refine ⟨C, hC, fun Q => ?_⟩
    let F : (Fin (d + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w Q
    have hF : AnalyticOnNhd ℂ F (polydisc (d + 1)) :=
      (analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _)
    exact htest F hF

theorem oneCoordinate_analytic_criterion {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1))) :
    ∃ (σ : ℕ → ℕ) (W : Torus m → Fin (d + 1) → ℂ), StrictMono σ ∧
      (∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) ∧
      let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p
      (A 1 ≠ ∞ ↔ ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : (Fin (d + 1) → ℂ) → ℂ,
        AnalyticOnNhd ℂ f (polydisc (d + 1)) → polyHardy p (f ∘ Φ) ≤ C * polyHardy p f) ∧
      (A 1 ≠ ∞ ↔ ∃ s : ℝ, 0 < s ∧ A s ≠ ∞) ∧
      (AnalyticHardyCompact m (d + 1) p Φ ↔ Tendsto A (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨σ, W, hσ, ht⟩ := polydisc_radial_ae_subsequence hd hΦ
  obtain ⟨hb, hscale⟩ := oneCoordinate_analytic_bounded_iff hp hd hΦ hσ.tendsto_atTop ht
  exact ⟨σ, W, hσ, ht, hb, hscale, oneCoordinate_analytic_compact_iff hp hd hΦ hσ.tendsto_atTop ht⟩

end

end PolydiscLean
