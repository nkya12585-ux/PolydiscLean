import PolydiscLean.LemmaPhase
open MeasureTheory Set
namespace PolydiscLean
noncomputable section

def phaseMix (A : ℝ) (U : ℂ → ℂ) (a : ℝ) (z : ℂ) :=
  (a:ℂ) * U z + ((1-a)*A:ℝ) * phasePole 1 z

theorem phaseMix_pos {U : ℂ → ℂ} {A a : ℝ} (hu : PositivePoles U A) (ha : a ∈ Icc (0:ℝ) 1) :
    PositivePoles (phaseMix A U a) A := by
  have h := (hu.scale a ha.1).add ((PositivePoles.atom 1 norm_one).scale ((1-a)*A)
    (mul_nonneg (sub_nonneg.mpr ha.2) hu.nonneg))
  rw [show a*A + (1-a)*A * 1 = A by ring] at h
  exact h

def phaseAngle (U : ℂ → ℂ) (x : Circle1) := -(U (boundaryPoint x)).im / (2*Real.pi)

theorem phaseMix_difference (U V : ℂ → ℂ) (A a : ℝ) (x : Circle1) :
    phaseAngle (phaseMix A U a) x - phaseAngle (phaseMix A V a) x = a * phaseQ U V x := by
  simp only [phaseAngle,phaseMix,phaseQ,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im]
  ring

def phaseDisc (U : ℂ → ℂ) (M r : ℝ) (x : Circle1) (z : ℂ) :=
  (r : ℂ) * boundaryPoint x * Complex.exp (-U z / M)

namespace PositivePoles
variable {U : ℂ → ℂ} {A : ℝ} (hu : PositivePoles U A)
include hu

theorem disc_diff (M r : ℝ) (x : Circle1) :
    DifferentiableOn ℂ (phaseDisc U M r x) unitDisc :=
  (differentiable_const _).differentiableOn.mul (hu.diff.neg.div_const _).cexp

theorem disc_center (M r : ℝ) (x : Circle1) :
    phaseDisc U M r x 0 = ((r * Real.exp (-A/M) : ℝ) : ℂ) * boundaryPoint x := by
  rw [phaseDisc,hu.center,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg]
  ring

theorem disc_radius {M r : ℝ} (hm : 0 < M) (hr : 0 ≤ r) (x : Circle1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖phaseDisc U M r x z‖ ≤ r := by
  rw [phaseDisc,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,
    show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _,mul_one,Complex.norm_exp,
    Complex.div_ofReal_re,Complex.neg_re]
  exact mul_le_of_le_one_right hr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu.real_nonneg hz)) hm.le))

theorem disc_boundary (M r : ℝ) (x u : Circle1) :
    phaseDisc U M r x (boundaryPoint u) =
      (r:ℂ) * boundaryPoint (x + ((phaseAngle U u / M : ℝ) : Circle1)) := by
  have hz : ‖boundaryPoint u‖ = 1 := Circle.norm_coe _
  have h : U (boundaryPoint u) = ((U (boundaryPoint u)).im : ℂ) * Complex.I := by
    simpa only [hu.real_zero hz,Complex.ofReal_zero,zero_add] using
      (Complex.re_add_im (U (boundaryPoint u))).symm
  have he (b : ℝ) : boundaryPoint (x+(b:Circle1)) =
      boundaryPoint x * Complex.exp (Complex.I * ((2*Real.pi*b:ℝ):ℂ)) := by
    rw [← boundary_exp]
    simp only [boundaryPoint,fourier_one,AddCircle.toCircle_add,Circle.coe_mul]
  rw [phaseDisc,he,← mul_assoc]
  congr 2
  unfold phaseAngle
  conv_lhs => rw [h]
  rw [show 2*Real.pi * (-(U (boundaryPoint u)).im / (2*Real.pi) / M) =
    -(U (boundaryPoint u)).im / M by
      rw [← mul_div_assoc,← mul_div_assoc,mul_comm (2 * Real.pi),mul_div_cancel_right₀ _ (by positivity)]]
  push_cast
  ring

end PositivePoles
end
end PolydiscLean
