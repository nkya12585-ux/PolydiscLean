import PolydiscLean.DiscJensen
open MeasureTheory Set Metric
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem discShift_bound {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖discShift a z‖ ≤ 1 := by
  rw [discShift,norm_div,div_le_one (norm_pos_iff.mpr (discShift_ne ha hz)),norm_sub_rev]
  have h := blaschke_square_identity a z
  have hl : 0 ≤ (1-‖a‖^2)*(1-‖z‖^2) :=
    mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg z])
  nlinarith [norm_nonneg (1-conj a*z)]

theorem DiscJensen.turn {ρ : ℝ} {g : DiscPoint → ℝ} (h : DiscJensen ρ g)
    {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a/(r:ℂ)‖ < 1)
    {f : ℂ → DiscPoint} (hf : Differentiable ℂ f) (hb : ∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ ρ) :
    g (f a) ≤ ∫ x, g (f ((r:ℂ)*boundaryPoint (discTurn (a/r) ha x))) ∂haar1 := by
  let b := a/(r:ℂ)
  let F := fun z => f ((r:ℂ)*discShift b z)
  have hd : DifferentiableOn ℂ F (closedBall (0:ℂ) 1) :=
    hf.comp_differentiableOn ((differentiable_const (r:ℂ)).differentiableOn.mul
      (discShift_diff ha).differentiableOn)
  have hu (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖F z‖ ≤ ρ := by
    apply hb
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (discShift_bound ha hz)
  have hc : ∀ᵐ x ∂haar1, ContinuousAt F (boundaryPoint x) := by
    refine ae_of_all _ fun x => ?_
    exact hf.continuous.continuousAt.comp ((continuous_const (y := (r:ℂ))).continuousAt.mul
      (discShift_diff ha (boundaryPoint x) (by simp [norm_boundaryPoint])).continuousAt)
  have he : F 0 = f a := by
    unfold F
    rw [discShift_zero]
    unfold b
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hl := h F (hd.mono (fun z hz => by simpa using (show ‖z‖ ≤ 1 from (show ‖z‖ < 1 from hz).le))) hu hc
  rw [he] at hl
  simpa only [discTurn_apply] using hl

end
end PolydiscLean
