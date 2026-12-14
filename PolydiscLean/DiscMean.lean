import PolydiscLean.DiscStartLaw
open MeasureTheory Set Filter Finset
namespace PolydiscLean
noncomputable section
namespace DiscProcess
variable {K : ℕ} (D : DiscProcess K)

def mean (a : Fin 2 → ℂ) (g : (Fin 2 → ℂ) → ℝ) :=
  (2:ℝ)⁻¹^K * ∑ i ∈ range (2^K),
    ∫ z, D.law a i K z * g (treeTorus D.B K D.t i z) ∂haar2

variable {a : Fin 2 → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1/4)
include ha

theorem mean_one : D.mean a (fun _ => 1) = 1 := by
  unfold mean
  simp_rw [mul_one,fun i => D.law_mass ha i K]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  rw [← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow]

theorem mean_bounds {g : (Fin 2 → ℂ) → ℝ} (hg : Continuous g) (hp : ∀ w, 0 ≤ g w) :
    D.mean a g ∈ Icc (1/4 * D.P.terminalMean D.H D.B K D.t g)
      (4 * D.P.terminalMean D.H D.B K D.t g) := by
  have h (i : ℕ) := hg.comp (treeTorus_continuous D.B K D.t i)
  have hi (i : ℕ) := compact_integrable (μ := haar2) ((D.law_cont ha i K).mul (h i))
  have hj (i : ℕ) := compact_integrable (μ := haar2)
    ((D.P.angularLaw_cont D.H D.hb K i K).mul (h i))
  unfold mean PhaseProfile.terminalMean
  constructor
  · rw [mul_left_comm,mul_sum _ _ (1/4:ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    rw [← integral_const_mul]
    refine integral_mono ((hj i).const_mul _) (hi i) fun z => ?_
    simp only [Pi.mul_apply,Function.comp_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.law_bounds ha i K z).1 (hp _)
  · rw [mul_left_comm (4:ℝ),mul_sum _ _ (4:ℝ)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
    rw [← integral_const_mul]
    refine integral_mono (hi i) ((hj i).const_mul _) fun z => ?_
    simp only [Pi.mul_apply,Function.comp_apply,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.law_bounds ha i K z).2 (hp _)

theorem mean_cutoff : 89/400 ≤ D.mean a D.χ := by
  have h := (D.mean_bounds ha D.χ.continuous (fun w => (D.cutoff w).1)).1
  linarith [D.mass]

theorem mean_embedding (Q : MvPolynomial (Fin 2) ℂ) :
    D.mean a (fun w => ‖MvPolynomial.eval w Q‖^2) ≤
      (4*(2*(fourierConstant+1)+1/100)) * (polyHardy 2 (fun w => MvPolynomial.eval w Q)).toReal := by
  rw [mul_assoc 4]
  exact (D.mean_bounds ha ((mvPoly_eval_continuous Q).norm.pow 2) (fun _ => sq_nonneg _)).2.trans
    (mul_le_mul_of_nonneg_left (D.embedding Q) (by norm_num))

end DiscProcess
end
end PolydiscLean

