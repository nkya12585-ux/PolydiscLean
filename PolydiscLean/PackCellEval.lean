import PolydiscLean.PackPoissonSubmean
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {f : (Fin d → ℂ) → ℂ} {p : ℝ}

def packData (p : ℝ) (f : (Fin d → ℂ) → ℂ) (x : Torus d) :=
  ‖f (schTorus x)‖^(p/2)

theorem packData_cont (hf : Differentiable ℂ f) (hp : 0 < p) :
    Continuous (packData p f) :=
  (hf.continuous.comp schTorus_continuous).norm.rpow_const (fun _ => Or.inr (half_pos hp).le)

theorem packData_power (hf : Differentiable ℂ f) (hp : 0 < p) :
    ENNReal.ofReal (∫ x, (packData p f x)^2 ∂torusMeasure d) = polyHardy p f := by
  erw [hardy_closed_boundary hf.differentiableOn hf.continuous.continuousOn hp,
    ofReal_integral_eq_lintegral_ofReal (pack_cont_integrable ((packData_cont hf hp).pow 2))
      (ae_of_all _ fun _ => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  have he : ray x 1 = schTorus x := by funext j; simp [ray,schTorus]
  simp only [Pi.pow_apply,he,packData]
  rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _),div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm]

theorem packCell_eval (hf : Differentiable ℂ f) (hp : 0 < p) {R : SchIndex d}
    {w : Fin d → ℂ} (hw : w ∈ schCell R) :
    ‖f w‖ₑ ^ p ≤ schSamplingBound d * ENNReal.ofReal ((packAvg (packData p f) R)^2) := by
  have ho : w ∈ polydisc d := by rw [← schCell_partition]; exact mem_iUnion.mpr ⟨R,hw⟩
  have hc := packData_cont hf hp
  have h : ‖f w‖^(p/2) ≤ 338^d * packAvg (packData p f) R := by
    refine (packPoisson_submean (half_pos hp) ho hf).trans ?_
    rw [packAvg,← integral_const_mul]
    refine integral_mono (pack_cont_integrable ((schPoisson_continuous ho).mul hc))
      ((pack_cont_integrable ((packP_cont R).mul hc)).const_mul _) fun x => ?_
    simp only [Pi.mul_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (schPoisson_compare_pi hw x) (Real.rpow_nonneg (norm_nonneg _) _)
  have hh := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (half_pos hp).le,ofReal_norm,
    ← ENNReal.rpow_two,← ENNReal.rpow_mul,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat] at hh
  exact hh

end
end PolydiscLean

