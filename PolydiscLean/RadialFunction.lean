import PolydiscLean.RadialMax
import PolydiscLean.SliceArea
open Real Metric Set MeasureTheory AddCircle
namespace PolydiscLean
noncomputable section
def rotMean (f : ℂ → ℂ) (p : ℝ) (z : ℂ) :=
  ∫ t, ‖f (z * boundaryPoint t)‖ ^ p ∂haar1

theorem rot_radial (f : ℂ → ℂ) (p : ℝ) (z : ℂ) :
    rotMean f p z = rotMean f p (‖z‖:ℂ) := by
  obtain ⟨s,hs⟩ := (homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective (Circle.exp z.arg)
  rw [homeomorphCircle_apply] at hs
  have e : (‖z‖:ℂ) * boundaryPoint s = z := by
    rw [boundaryPoint,fourier_one,hs]
    exact Complex.norm_mul_exp_arg_mul_I z
  have d (t : Circle1) : (‖z‖:ℂ) * boundaryPoint (s+t) = z * boundaryPoint t := by
    have a : boundaryPoint (s+t) = boundaryPoint s * boundaryPoint t := by
      simp [boundaryPoint,fourier_one,toCircle_add]
    rw [a,← mul_assoc,e]
  unfold rotMean
  simpa only [d] using integral_add_left_eq_self (μ := haar1) (fun t => ‖f ((‖z‖:ℂ)*boundaryPoint t)‖ ^ p) s

theorem rot_joint {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p R : ℝ}
    (hp : 0 < p) (hR : R < 1) :
    ContinuousOn (fun x : ℂ × Circle1 => ‖f (x.1 * boundaryPoint x.2)‖ ^ p)
      (closedBall (0:ℂ) R ×ˢ univ) := by
  have h : Continuous boundaryPoint := (fourier 1).continuous
  apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hp.le)
  apply ContinuousOn.norm
  apply hf.continuousOn.comp (continuous_fst.mul (h.comp continuous_snd)).continuousOn
  intro x hx
  change ‖x.1 * boundaryPoint x.2‖ < 1
  rw [norm_mul,show ‖boundaryPoint x.2‖ = 1 from Circle.norm_coe _,mul_one]
  exact lt_of_le_of_lt (by simpa [mem_closedBall] using hx.1) hR

set_option maxHeartbeats 300000 in
theorem rot_cont {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p R : ℝ}
    (hp : 0 < p) (hR : R < 1) : ContinuousOn (rotMean f p) (closedBall 0 R) := by
  have h := rot_joint hf hp hR
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) R).prod isCompact_univ).exists_bound_of_continuousOn h
  apply continuousOn_of_dominated (F := fun z t => ‖f (z * boundaryPoint t)‖ ^ p) (μ := haar1) (bound := fun _ => C)
  · intro z hz
    have a := h.comp_continuous (continuous_const.prodMk continuous_id)
      (show ∀ t : Circle1, (z,t) ∈ closedBall (0:ℂ) R ×ˢ univ from fun _ => ⟨hz,trivial⟩)
    exact a.aestronglyMeasurable
  · exact fun z hz => ae_of_all _ fun t => hC (z,t) ⟨hz,trivial⟩
  · exact integrable_const _
  · apply ae_of_all
    intro t
    apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hp.le)
    apply ContinuousOn.norm
    apply hf.continuousOn.comp (continuous_id.mul (continuous_const (y := boundaryPoint t))).continuousOn
    intro z hz
    change ‖z * boundaryPoint t‖ < 1
    rw [norm_mul,show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,mul_one]
    exact lt_of_le_of_lt (by simpa [mem_closedBall] using hz) hR
end
end PolydiscLean
