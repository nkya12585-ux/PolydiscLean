import PolydiscLean.CircleLift
import Mathlib.Analysis.Complex.AbsMax
open MeasureTheory Filter Set Metric AddCircle
open scoped Topology Polynomial
namespace PolydiscLean
noncomputable section

def DiscPoly (f : ℂ → DiscPoint) := ∀ j, ∃ p : ℂ[X], ∀ z, f z j = p.eval z

theorem DiscPoly.diff {f : ℂ → DiscPoint} (hf : DiscPoly f) : Differentiable ℂ f := by
  refine differentiable_pi.mpr fun j => ?_
  obtain ⟨p,hp⟩ := hf j
  simp_rw [hp]
  exact p.differentiable

theorem DiscPoly.add {f g : ℂ → DiscPoint} (hf : DiscPoly f) (hg : DiscPoly g) :
    DiscPoly (fun z => f z + g z) := by
  intro j
  obtain ⟨p,hp⟩ := hf j
  obtain ⟨q,hq⟩ := hg j
  exact ⟨p+q,by simp [hp,hq]⟩

theorem discPoly_const (x : DiscPoint) : DiscPoly (fun _ => x) :=
  fun j => ⟨Polynomial.C (x j),by simp⟩

theorem DiscPoly.recenter {f : ℂ → DiscPoint} (hf : DiscPoly f) (a : DiscPoint) (c : ℂ) :
    DiscPoly (fun z => a + c • (f z - f 0)) := by
  intro j
  obtain ⟨p,hp⟩ := hf j
  exact ⟨Polynomial.C (a j)+Polynomial.C c*(p-Polynomial.C (f 0 j)),by simp [hp]⟩

theorem discPoly_sum {α : Type} (s : Finset α) {f : α → ℂ → DiscPoint}
    (hf : ∀ i, DiscPoly (f i)) : DiscPoly (fun z => ∑ i ∈ s, f i z) := by
  intro j
  choose p hp using fun i => hf i j
  refine ⟨∑ i ∈ s, p i,fun z => ?_⟩
  simp only [Finset.sum_apply,hp,Polynomial.eval_finsetSum]

theorem disc_boundary_max {f : ℂ → DiscPoint} (hf : Differentiable ℂ f)
    {ρ : ℝ} (h : ∀ u, ‖f (boundaryPoint u)‖ ≤ ρ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖f z‖ ≤ ρ := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0:ℂ) 1) isBounded_ball
    hf.diffContOnCl ?_ (by simpa [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] using hz)
  intro w hw
  rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hw
  let x : Circle := ⟨w,hw⟩
  obtain ⟨u,hu⟩ := (homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective x
  have he : boundaryPoint u = w := by
    simpa only [boundaryPoint,fourier_one,homeomorphCircle_apply] using congrArg (fun v : Circle => (v:ℂ)) hu
  rw [← he]
  exact h u

end
end PolydiscLean


