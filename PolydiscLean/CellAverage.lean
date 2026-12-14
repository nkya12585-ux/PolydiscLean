import PolydiscLean.BallSubmean
open MeasureTheory Metric Real Set
open scoped ENNReal
namespace PolydiscLean
theorem local_ball_square {f : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall z R)) :
    π * R^2 * ‖f z‖^2 ≤ ∫ w in ball z R, ‖f w‖^2 := by
  let g := fun w : ℂ => f (w+z)
  have hg : DifferentiableOn ℂ g (closedBall 0 R) := by
    apply hf.comp (differentiable_id.add_const z).differentiableOn
    intro w hw
    simpa [mem_closedBall,dist_eq_norm] using hw
  have h := local_ball_square_zero hR hg
  have e : (fun w : ℂ => w+z) '' ball 0 R = ball z R := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa [mem_ball,dist_eq_norm] using hv
    · intro hw
      refine ⟨w-z,?_,sub_add_cancel _ _⟩
      simpa [mem_ball,dist_eq_norm] using hw
  have mp := measurePreserving_add_right (volume : Measure ℂ) z
  have hp := mp.setIntegral_image_emb (Homeomorph.addRight z).measurableEmbedding
    (fun w => ‖f w‖^2) (ball (0:ℂ) R)
  rw [e] at hp
  rw [hp]
  simpa [g] using h

theorem cell_average_squared {f : ℂ → ℂ} {u z : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : dist u z ≤ t/32) (hf : DifferentiableOn ℂ f (closedBall z (t/8))) :
    (t * ‖f u‖)^2 ≤ 256 * ∫ w in ball z (t/8), ‖f w‖^2 ∂areaMeasure := by
  have hsub : closedBall u (t/16) ⊆ closedBall z (t/8) := by
    intro w hw
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w u z]
  have a := local_ball_square (by positivity : 0 < t/16) (hf.mono hsub)
  have hc : IntegrableOn (fun w => ‖f w‖^2) (ball z (t/8)) (volume : Measure ℂ) :=
    (hf.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
  have b := setIntegral_mono_set hc (ae_of_all _ (fun w => sq_nonneg ‖f w‖))
    (ae_of_all _ (cell_ball_subset ht hz))
  have d := a.trans b
  rw [areaMeasure,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_inv,ENNReal.toReal_ofReal pi_pos.le]
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  calc
    _ = 256 * (π * (t/16)^2 * ‖f u‖^2) := by ring
    _ ≤ 256 * (∫ w in ball z (t/8), ‖f w‖^2) := by gcongr
    _ = _ := by field_simp
end PolydiscLean
