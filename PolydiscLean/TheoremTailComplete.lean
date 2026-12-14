import PolydiscLean.CollarReverse
import PolydiscLean.CollarLimits
import PolydiscLean.QuantitativeTheoremAll

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def collarWindowLimit {d : ℕ} (μ : Measure (Fin (d+1) → ℂ)) (p : ℝ) :=
  ⨅ n, oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d+1) (radii n).val)) p 1

def collarPolynomialLimit {d : ℕ} (μ : Measure (Fin d → ℂ)) (p : ℝ) :=
  ⨅ n, polynomialCollarPower μ p (radii n).val

theorem tail_power_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K L U V : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ U ≠ ∞ ∧ V ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    (analyticCompBounds p Φ).Nonempty →
    let μ := (torusMeasure m).map W
    let A := collarWindowLimit μ p
    let M := collarPolynomialLimit μ p
    let E := analyticHardyEssentialPower p Φ
    A ≤ K * M ∧ M ≤ L * A ∧ E ≤ U * M ∧ M ≤ V * E := by
  obtain ⟨K,hK,hnec⟩ := necessity_bounded_of_poly_measure (d := d) hp
  obtain ⟨L,hL,hrev⟩ := collar_reverse_uniform (d := d) hp
  let U := ((2 : ℝ≥0∞) ^ p * 2) ^ 2
  let V := ((((d + 1 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ p * (1 + (2 : ℝ≥0∞) ^ p))) /
        (ENNReal.ofReal (1 / 2)) ^ p)
  have hα : (ENNReal.ofReal (1 / 2)) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (by norm_num) ENNReal.ofReal_ne_top).ne'
  refine ⟨K,L,U,V,hK,hL,by unfold U; finiteness,by unfold V; rw [div_eq_mul_inv]; finiteness,?_⟩
  intro m Φ hd hΦ W σ hσ ht hb μ A M E
  obtain ⟨C,hC,hcomp⟩ := hb
  obtain ⟨hprob,hμ,hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  have hpol (Q : MvPolynomial (Fin (d+1)) ℂ) :
      (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q) := by
    let f := fun w => MvPolynomial.eval w Q
    have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval Q
    rw [← hpush p hp f hf.continuous hf.differentiableOn]
    exact hcomp f ((analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _))
  have ha := ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hC) (hnec μ hμ hC hpol)
  refine ⟨?_, hrev hd hΦ hσ ht ha, analyticHardyEssentialPower_le_collar hp hd hΦ hσ ht,
    collar_le_analyticHardyEssentialPower hp hd hΦ hσ ht⟩
  have hA := tendsto_atTop_iInf ((collar_testPower_antitone μ p).comp_monotone radii_mono)
  have hM := (ENNReal.continuous_const_mul hK).continuousAt.tendsto.comp (polynomialCollarPower_limit μ p)
  refine le_of_tendsto_of_tendsto' hA hM fun n => ?_
  have hf := ne_top_of_le_ne_top hC (polynomialCollarPower_le_of_embedding μ hpol (radii n).val)
  exact hnec (μ.restrict (polydiscCollar (d+1) (radii n).val)) (ae_restrict_of_ae hμ)
    hf (polynomial_collar_embedding μ hμ hp _)

theorem theorem_tail {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K L U V : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ U ≠ ∞ ∧ V ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    (analyticCompBounds p Φ).Nonempty →
    let μ := (torusMeasure m).map W
    let A := collarWindowLimit μ p ^ (1/p)
    let M := collarPolynomialLimit μ p ^ (1/p)
    let E := analyticHardyEssentialPower p Φ ^ (1/p)
    Tendsto (fun t => oneCoordinateTestPowerConstantTotal
      (μ.restrict (polydiscCollar (d+1) t)) p 1 ^ (1/p)) (𝓝[<] 1) (𝓝 A) ∧
    Tendsto (fun t => polynomialCollarPower μ p t ^ (1/p)) (𝓝[<] 1) (𝓝 M) ∧
    A ≤ K * M ∧ M ≤ L * A ∧ E ≤ U * A ∧ A ≤ V * E := by
  obtain ⟨K,L,U,V,hK,hL,hU,hV,h⟩ := tail_power_uniform (d := d) hp
  have hr : 0 ≤ 1/p := by positivity
  refine ⟨K^(1/p),L^(1/p),(U*L)^(1/p),(K*V)^(1/p),
    ENNReal.rpow_ne_top_of_nonneg hr hK, ENNReal.rpow_ne_top_of_nonneg hr hL,
    ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.mul_ne_top hU hL),
    ENNReal.rpow_ne_top_of_nonneg hr (ENNReal.mul_ne_top hK hV),?_⟩
  intro m Φ hd hΦ W σ hσ ht hb μ A M E
  obtain ⟨ha,hm,he,hv⟩ := h hd hΦ hσ ht hb
  have root {x y c : ℝ≥0∞} (hx : x ≤ c * y) : x^(1/p) ≤ c^(1/p) * y^(1/p) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr]
    exact ENNReal.rpow_le_rpow hx hr
  exact ⟨ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    (collar_testPower_tendsto_one_left μ p),
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      (polynomialCollarPower_tendsto_one_left μ p),
    root ha, root hm, root (he.trans ((mul_le_mul' le_rfl hm).trans_eq (mul_assoc _ _ _).symm)),
    root (ha.trans ((mul_le_mul' le_rfl hv).trans_eq (mul_assoc _ _ _).symm))⟩

end
end PolydiscLean
