import PolydiscLean.PeakApprox

open MeasureTheory Set Filter AddCircle
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

set_option maxHeartbeats 500000 in
theorem closedPolydisc_lintegral_tendsto_of_polynomial_approx {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {d : ℕ}
    {W : α → Fin d → ℂ} (hW : Measurable W) (hclosed : ∀ᵐ x ∂μ, W x ∈ closedPolydisc d)
    {p : ℝ} (hp : 0 < p) {f : (Fin d → ℂ) → ℂ} {C : ℝ}
    (hbound : ∀ w ∈ closedPolydisc d, ‖f w‖ ≤ C)
    {Q : ℕ → MvPolynomial (Fin d) ℂ}
    (hQ : ∀ n w, w ∈ closedPolydisc d → ‖f w - MvPolynomial.eval w (Q n)‖ ≤ 1 / (n + 1 : ℝ)) :
    Tendsto (fun n => ∫⁻ x, ‖MvPolynomial.eval (W x) (Q n)‖ₑ ^ p ∂μ) atTop
      (𝓝 (∫⁻ x, ‖f (W x)‖ₑ ^ p ∂μ)) := by
  let G := fun n x => MvPolynomial.eval (W x) (Q n)
  let B := ENNReal.ofReal (C + 1) ^ p
  have hmeas (n : ℕ) : Measurable (fun x => ‖G n x‖ₑ ^ p) :=
    (((differentiable_mvPolynomial_eval (Q n)).continuous.measurable.comp hW).eNorm).pow_const _
  have hε : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ₑ ^ p ≤ B := by
    filter_upwards [hclosed] with x hx
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have he : 1 / (n + 1 : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      ‖G n x‖ = ‖(G n x - f (W x)) + f (W x)‖ := by rw [sub_add_cancel]
      _ ≤ ‖G n x - f (W x)‖ + ‖f (W x)‖ := norm_add_le _ _
      _ ≤ C + 1 := by rw [norm_sub_rev, add_comm C]; exact add_le_add ((hQ n _ hx).trans he) (hbound _ hx)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ‖G n x‖ₑ ^ p) atTop (𝓝 (‖f (W x)‖ₑ ^ p)) := by
    filter_upwards [hclosed] with x hx
    have h : Tendsto (fun n => G n x) atTop (𝓝 (f (W x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => norm_nonneg _)
        (fun n => by rw [norm_sub_rev]; exact hQ n _ hx)
    exact (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp h.eNorm
  exact tendsto_lintegral_of_dominated_convergence (fun _ => B) hmeas hle
    (by rw [lintegral_const]; exact ENNReal.mul_ne_top (by dsimp [B]; finiteness) (measure_ne_top _ _)) ht

theorem polynomial_measure_embedding_extend {d : ℕ} (μ : Measure (Fin d → ℂ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {p : ℝ} (hp : 0 < p) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      K * polyHardy p (fun z => MvPolynomial.eval z Q))
    {f : (Fin d → ℂ) → ℂ} (hf : ContinuousOn f (closedPolydisc d))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖f w - MvPolynomial.eval w Q‖ ≤ ε) :
    (∫⁻ w, ‖f w‖ₑ ^ p ∂μ) ≤ K * (∫⁻ u, ‖f (boundaryValues u)‖ₑ ^ p ∂torusMeasure d) := by
  have hcp : IsCompact (closedPolydisc d) := by
    have he : closedPolydisc d = Set.pi univ (fun _ : Fin d => Metric.closedBall (0 : ℂ) 1) := by
      ext w
      simp [closedPolydisc, Set.mem_pi, Metric.mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn hf
  choose Q hQ using fun n : ℕ => happrox (1 / (n + 1 : ℝ)) (by positivity)
  have hbound (n : ℕ) := hpoly (Q n)
  have hleft :=
    closedPolydisc_lintegral_tendsto_of_polynomial_approx μ measurable_id hμ hp hC hQ
  have hboundary : ∀ᵐ u ∂torusMeasure d, boundaryValues u ∈ closedPolydisc d :=
    ae_of_all _ fun u j => (Circle.norm_coe _).le
  have hright := closedPolydisc_lintegral_tendsto_of_polynomial_approx
    (torusMeasure d) (measurable_boundaryValues d) hboundary hp hC hQ
  have hr (n : ℕ) : polyHardy p (fun z => MvPolynomial.eval z (Q n)) =
      ∫⁻ u, ‖MvPolynomial.eval (boundaryValues u) (Q n)‖ₑ ^ p ∂torusMeasure d := by
    have hP := differentiable_mvPolynomial_eval (Q n)
    have he (u : Torus d) : ray u 1 = boundaryValues u := by ext j; simp [ray, boundaryValues]
    simpa only [he] using hardy_closed_boundary hP.differentiableOn hP.continuous.continuousOn hp
  exact le_of_tendsto_of_tendsto' hleft
    ((ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp hright)
    (fun n => by simpa only [id_eq, Function.comp_apply, ← hr] using hbound n)

theorem polynomial_measure_embedding_vector_bound {d N : ℕ} (μ : Measure (Fin d → ℂ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {p : ℝ} (hp : 0 < p) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ, (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤
      K * polyHardy p (fun z => MvPolynomial.eval z Q))
    (G : Fin N → (Fin d → ℂ) → ℂ) (hc : ∀ i, ContinuousOn (G i) (closedPolydisc d))
    (happrox : ∀ i ε, 0 < ε → ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖G i w - MvPolynomial.eval w Q‖ ≤ ε) :
    vectorPower μ p (fun w i => G i w) ≤ khLow p * khHigh ⌈p / 2⌉₊ * K *
      vectorPower (torusMeasure d) p (fun u i => G i (boundaryValues u)) := by
  let n : ℕ := ⌈p / 2⌉₊
  let M : ℝ≥0∞ := Fintype.card (Fin N → Bool)
  have hM0 : M ≠ 0 := by dsimp [M]; positivity
  have hMfin : M ≠ ∞ := by dsimp [M]; finiteness
  have hcMix (s : Fin N → Bool) : ContinuousOn (mix G s) (closedPolydisc d) := by
    unfold mix walk signed
    apply continuousOn_finsetSum
    intro i _
    split
    · exact hc i
    · exact (hc i).neg
  have hclosed : IsClosed (closedPolydisc d) := by
    have he : closedPolydisc d = ⋂ j : Fin d, {w | ‖w j‖ ≤ 1} := by ext; simp [closedPolydisc]
    rw [he]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const
  have hm (s : Fin N → Bool) : AEMeasurable (fun w => ‖mix G s w‖ₑ ^ p) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact (((hcMix s).aestronglyMeasurable hclosed.measurableSet).aemeasurable.eNorm).pow_const _
  have hboundary : MapsTo boundaryValues univ (closedPolydisc d) :=
    fun u _ j => (Circle.norm_coe _).le
  have hcB : Continuous (boundaryValues : Torus d → Fin d → ℂ) :=
    continuous_pi fun j => ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))
  have hmB (s : Fin N → Bool) : AEMeasurable (fun u => ‖mix G s (boundaryValues u)‖ₑ ^ p)
      (torusMeasure d) :=
    (((hcMix s).comp_continuous hcB (fun u => hboundary (mem_univ u))).measurable.eNorm.pow_const _).aemeasurable
  let X := fun w i => G i w
  let Y := fun (u : Torus d) i => G i (boundaryValues u)
  have hsign (s : Fin N → Bool) : signPower μ p X s ≤ K * signPower (torusMeasure d) p Y s :=
    polynomial_measure_embedding_extend μ hμ hp hK hpoly (hcMix s) (uniform_mvPoly_mix G happrox s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun s _ => hsign s
  rw [← Finset.mul_sum] at hsum
  have hb := (kh_integral μ p hp n (Nat.le_ceil _) X (fun s => hm s)).1
  have hB := (kh_integral (torusMeasure d) p hp n (Nat.le_ceil _) Y (fun s => hmB s)).2
  have hmul : M * vectorPower μ p X ≤ M *
      (khLow p * khHigh n * K * vectorPower (torusMeasure d) p Y) := by
    refine (hb.trans (mul_le_mul' le_rfl (hsum.trans (mul_le_mul' le_rfl hB)))).trans_eq ?_
    dsimp [M]
    ac_rfl
  have hcanc := mul_le_mul' (le_refl M⁻¹) hmul
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMfin, one_mul, one_mul] at hcanc

end

end PolydiscLean
