import PolydiscLean.VectorArea
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace PolydiscLean

theorem isolate_coordinate {u b H : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℂ u z) (hb : DifferentiableAt ℂ b (u z))
    (hH : DifferentiableAt ℂ H z) :
    deriv (fun w => b (u w) * H w) z - b (u z) * deriv H z =
      deriv b (u z) * deriv u z * H z := by
  have hcomp : HasDerivAt (fun w => b (u w)) (deriv b (u z) * deriv u z) z :=
    hb.hasDerivAt.comp z hu.hasDerivAt
  change deriv ((fun w => b (u w)) * H) z - _ = _
  rw [(hcomp.mul hH.hasDerivAt).deriv]
  ring

theorem recover_coordinate {u b H : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℂ u z) (hb : DifferentiableAt ℂ b (u z))
    (hH : DifferentiableAt ℂ H z) (hb₀ : ‖b (u z)‖ ≤ 1) :
    ‖deriv b (u z) * deriv u z * H z‖ ≤
      ‖deriv (fun w => b (u w) * H w) z‖ + ‖deriv H z‖ := by
  rw [← isolate_coordinate hu hb hH]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg (deriv H z)) hb₀) _
end PolydiscLean
