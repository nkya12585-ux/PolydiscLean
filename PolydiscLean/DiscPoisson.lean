import PolydiscLean.TheoremAllSufficiency
import PolydiscLean.PointEval
import Mathlib.Analysis.Complex.Poisson
open MeasureTheory Metric Real Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem circleAverage_rot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℂ → E) (s : ℝ) :
    circleAverage F 0 s = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) ∂haar1 := by
  unfold circleAverage
  have hpi : (2 * π) ≠ 0 := by positivity
  have h := intervalIntegral.integral_comp_mul_left (fun θ => F (circleMap 0 s θ)) hpi
      (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero,mul_one] at h
  rw [← h]
  have heq_fun : ∀ x : ℝ, F (circleMap 0 s (2 * π * x)) = F ((s : ℂ) * boundaryPoint (x : Circle1)) := by
    intro x
    have hcm : circleMap 0 s (2 * π * x) = (s : ℂ) * boundaryPoint (x : Circle1) := by
      rw [circleMap_zero]
      change (s : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I) =
        (s : ℂ) * fourier (T := (1 : ℝ)) 1 (x : Circle1)
      rw [fourier_apply]
      congr 2
      push_cast
      ring
    rw [hcm]
  have ev : (volume : Measure Circle1) = haar1 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  calc
    ∫ x in (0 : ℝ)..1, F (circleMap 0 s (2 * π * x))
      = ∫ x in (0 : ℝ)..1, F ((s : ℂ) * boundaryPoint (x : Circle1)) :=
          intervalIntegral.integral_congr fun x _ => heq_fun x
    _ = ∫ x in (0 : ℝ)..0 + 1, F ((s : ℂ) * boundaryPoint (x : Circle1)) := by rw [zero_add]
    _ = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) :=
          UnitAddCircle.intervalIntegral_preimage 0 (fun t : Circle1 => F ((s : ℂ) * boundaryPoint t))
    _ = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) ∂haar1 := by rw [ev]


def discPoisson (w : ℂ) (x : Circle1) := (1-‖w‖^2)/‖boundaryPoint x - w‖^2

theorem discPoisson_pos {w : ℂ} (hw : ‖w‖ < 1) (x : Circle1) : 0 < discPoisson w x := by
  have h : boundaryPoint x ≠ w := fun he => hw.ne (he ▸ norm_boundaryPoint x)
  exact div_pos (by nlinarith [norm_nonneg w]) (pow_pos (norm_sub_pos_iff.mpr h) _)

theorem continuous_discPoisson {w : ℂ} (hw : ‖w‖ < 1) : Continuous (discPoisson w) := by
  have hc : Continuous fun x => ‖boundaryPoint x - w‖ ^ 2 := by
    have h := continuous_boundaryPoint
    fun_prop
  unfold discPoisson
  refine continuous_const.div hc ?_
  intro x
  exact pow_ne_zero 2 (norm_sub_pos_iff.mpr
    (show boundaryPoint x ≠ w from fun he => hw.ne (he ▸ norm_boundaryPoint x))).ne'

theorem discPoisson_average {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ x, discPoisson w x • f (boundaryPoint x) ∂haar1) = f w := by
  have h := hf.diffContOnCl.circleAverage_poissonKernel_smul'
    (show w ∈ ball (0:ℂ) 1 by simpa)
  rw [circleAverage_rot] at h
  simpa only [Complex.ofReal_one,one_mul,sub_zero,norm_boundaryPoint,one_pow,discPoisson] using h

theorem discPoisson_mass {w : ℂ} (hw : ‖w‖ < 1) : (∫ x, discPoisson w x ∂haar1) = 1 := by
  have h := discPoisson_average (f := fun _ => 1) (differentiable_const _) hw
  rw [integral_smul_const] at h
  simpa using h

end
end PolydiscLean



