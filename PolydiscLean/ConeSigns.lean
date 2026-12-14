import PolydiscLean.HardyRandomization
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ} {ι : Type*} [Fintype ι]

theorem slice_mix_deriv {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m))
    (u : Torus m) (s : ι → Bool) {z : ℂ} (hz : z ∈ unitDisc) :
    deriv (slice (mix G s) u) z = walk (fun i => deriv (slice (G i) u) z) s := by
  have h (i : ι) : DifferentiableAt ℂ (slice (G i) u) z :=
    (slice_diff (hg i) u z hz).differentiableAt
      ((show IsOpen unitDisc from isOpen_lt continuous_norm continuous_const).mem_nhds hz)
  have e : slice (mix G s) u = ∑ i, (if s i then slice (G i) u else -slice (G i) u) := by
    funext w
    rw [Finset.sum_apply]
    unfold slice mix walk signed
    apply sum_congr rfl
    intro i _
    split <;> rfl
  rw [e,deriv_sum]
  · unfold walk signed
    apply sum_congr rfl
    intro i _
    split <;> simp
  · intro i _
    split
    · exact h i
    · exact (h i).neg
end
end PolydiscLean
