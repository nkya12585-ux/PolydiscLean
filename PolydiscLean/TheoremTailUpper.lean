import PolydiscLean.TheoremTail
import Mathlib.Algebra.MvPolynomial.Monad

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

def dilateMvPolynomial {d : ℕ} (r : ℝ) (Q : MvPolynomial (Fin d) ℂ) :
    MvPolynomial (Fin d) ℂ :=
  MvPolynomial.bind₁ (fun j => MvPolynomial.C (r : ℂ) * MvPolynomial.X j) Q

theorem eval_dilateMvPolynomial {d : ℕ} (r : ℝ) (Q : MvPolynomial (Fin d) ℂ) (w : Fin d → ℂ) :
    MvPolynomial.eval w (dilateMvPolynomial r Q) = MvPolynomial.eval ((r : ℂ) • w) Q := by
  change MvPolynomial.aeval w (dilateMvPolynomial r Q) = MvPolynomial.aeval ((r : ℂ) • w) Q
  rw [dilateMvPolynomial, MvPolynomial.aeval_bind₁]
  have he : (fun i => MvPolynomial.aeval w (MvPolynomial.C (r : ℂ) * MvPolynomial.X i)) =
      (r : ℂ) • w := by
    funext j
    simp
  rw [he]

def polynomialDilationErrorPower {d : ℕ} (μ : Measure (Fin d → ℂ)) (p r : ℝ) : ℝ≥0∞ :=
  ⨆ Q : {Q : MvPolynomial (Fin d) ℂ // polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1},
    ∫⁻ w, ‖MvPolynomial.eval w Q.val - MvPolynomial.eval ((r : ℂ) • w) Q.val‖ₑ ^ p ∂μ

set_option maxHeartbeats 600000 in
theorem polynomial_dilation_error_le_collar {d : ℕ} (μ : Measure (Fin d → ℂ))
    {p t : ℝ} (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Radius, 1 - (1 - t) / 4 ≤ r.val →
      polynomialDilationErrorPower μ p r.val ≤
        (2 : ℝ≥0∞) ^ p * 2 * polynomialCollarPower μ p t +
          (ENNReal.ofReal (C * (1 - r.val))) ^ p * μ univ := by
  obtain ⟨C, hC0, hC⟩ := polydisc_dilation_sub_bound (m := d) hp ht0 ht1
  refine ⟨C, hC0, fun r hr => iSup_le fun Q => ?_⟩
  let f : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w Q.val
  let g : (Fin d → ℂ) → ℂ := fun w => MvPolynomial.eval w (dilateMvPolynomial r.val Q.val)
  let ν := μ.restrict (polydiscCollar d t)
  let κ := μ.restrict (polydiscCore d t)
  let M := polynomialCollarPower μ p t
  let δ := ENNReal.ofReal (C * (1 - r.val))
  have hval (w : Fin d → ℂ) : g w = f ((r.val : ℂ) • w) :=
    eval_dilateMvPolynomial r.val Q.val w
  change (∫⁻ w, ‖f w - f ((r.val : ℂ) • w)‖ₑ ^ p ∂μ) ≤ _ 
  simp_rw [← hval]
  have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval Q.val
  have hg : Differentiable ℂ g := differentiable_mvPolynomial_eval (dilateMvPolynomial r.val Q.val)
  have hgnorm : polyHardy p g ≤ 1 := by
    have he : g = fun w => f ((r.val : ℂ) • w) := funext hval
    rw [he]
    exact (polyHardy_dilation_le r.property.1 r.property.2.le f).trans Q.property
  have hν : (∫⁻ w, ‖f w - g w‖ₑ ^ p ∂ν) ≤ (2 : ℝ≥0∞) ^ p * 2 * M := by
    have hfm : Measurable (fun w => ‖f w‖ₑ ^ p) := hf.continuous.measurable.eNorm.pow_const _
    let I := fun P : {P : MvPolynomial (Fin d) ℂ // polyHardy p (fun w => MvPolynomial.eval w P) ≤ 1} =>
      ∫⁻ w, ‖MvPolynomial.eval w P.val‖ₑ ^ p ∂ν
    have hF : (∫⁻ w, ‖f w‖ₑ ^ p ∂ν) ≤ M := le_iSup I Q
    have hG : (∫⁻ w, ‖g w‖ₑ ^ p ∂ν) ≤ M := le_iSup I ⟨dilateMvPolynomial r.val Q.val, hgnorm⟩
    calc
      _ ≤ ∫⁻ w, (2 : ℝ≥0∞) ^ p * (‖f w‖ₑ ^ p + ‖g w‖ₑ ^ p) ∂ν :=
        lintegral_mono fun w => (ENNReal.rpow_le_rpow (eNorm_sub_le : ‖f w - g w‖ₑ ≤ ‖f w‖ₑ + ‖g w‖ₑ) hp.le).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_left hfm]
        exact (mul_le_mul' le_rfl (add_le_add hF hG)).trans_eq (by rw [mul_assoc, two_mul])
  have hκ : (∫⁻ w, ‖f w - g w‖ₑ ^ p ∂κ) ≤ δ ^ p * μ univ := by
    have h₁ (w : Fin d → ℂ) (hw : w ∈ polydiscCore d t) : ‖f w - g w‖ₑ ≤ δ := by
      have hnorm : polyHardy p f ≤ 1 := Q.property
      have hfin : polyHardy p f ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hnorm
      have hrpow : (polyHardy p f).toReal ^ (1 / p) ≤ 1 :=
        Real.rpow_le_one ENNReal.toReal_nonneg
          (by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hnorm) (by positivity)
      rw [hval, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hC f hf.differentiableOn hfin w hw r.val hr r.property.2.le).trans
        (mul_le_of_le_one_right (mul_nonneg hC0 (sub_nonneg.mpr r.property.2.le)) hrpow))
    calc
      _ ≤ ∫⁻ _, δ ^ p ∂κ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_polydiscCore d t)] with w hw
        exact ENNReal.rpow_le_rpow (h₁ w hw) hp.le
      _ ≤ _ := by
        rw [lintegral_const]
        exact mul_le_mul' le_rfl (Measure.restrict_le_self (s := polydiscCore d t) (μ := μ) _)
  have hsplit : ν + κ = μ := restrict_polydiscCollar_add_core μ t
  conv_lhs => rw [← hsplit, lintegral_add_measure]
  exact add_le_add hν hκ

theorem polynomial_dilation_error_limsup_le_each_collar {d : ℕ} (μ : Measure (Fin d → ℂ))
    [IsFiniteMeasure μ] {p t : ℝ} (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Filter.limsup (fun n => polynomialDilationErrorPower μ p (radii n).val) atTop ≤
      (2 : ℝ≥0∞) ^ p * 2 * polynomialCollarPower μ p t := by
  obtain ⟨C, _, hC⟩ := polynomial_dilation_error_le_collar μ hp ht0 ht1
  let α := (2 : ℝ≥0∞) ^ p * 2 * polynomialCollarPower μ p t
  let G := fun n => ENNReal.ofReal (C * (1 - (radii n).val)) ^ p
  have hG : Tendsto G atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub radii_tendsto)
    have hb : Tendsto (fun n => ENNReal.ofReal (C * (1 - (radii n).val))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    simpa only [G, Function.comp_def, ENNReal.zero_rpow_of_pos hp] using
      (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hb
  have ht : Tendsto (fun n => α + G n * μ univ) atTop (𝓝 α) := by
    have ht' := (ENNReal.continuous_mul_const (measure_ne_top μ univ)).continuousAt.tendsto.comp hG
    simpa only [Function.comp_def, zero_mul, add_zero] using (tendsto_const_nhds (x := α)).add ht'
  have hclose : ∀ᶠ n in atTop, 1 - (1 - t) / 4 < (radii n).val :=
    (tendsto_order.mp radii_tendsto).1 _ (by linarith)
  have hle : ∀ᶠ n in atTop, polynomialDilationErrorPower μ p (radii n).val ≤ α + G n * μ univ :=
    hclose.mono fun n hn => hC (radii n) hn.le
  exact (limsup_le_limsup hle (by isBoundedDefault) (by isBoundedDefault)).trans_eq ht.limsup_eq

end

end PolydiscLean
