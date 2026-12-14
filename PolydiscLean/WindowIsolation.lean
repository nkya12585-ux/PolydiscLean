import PolydiscLean.WindowBlaschkeBounds
open scoped ComplexConjugate
namespace PolydiscLean

theorem window_isolate_pointwise {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 < C) {ξ z : ℂ} {u H : ℂ → ℂ}
    (hξ : ‖ξ‖ = 1) (hu : ‖u z‖ ≤ 1) (hw : ‖u z-ξ‖ ≤ C*t)
    (hud : DifferentiableAt ℂ u z) (hHd : DifferentiableAt ℂ H z) :
    ‖deriv u z * H z‖ ≤ ((1+C)^2*t) *
      (‖deriv (fun w => windowBlaschke t ξ (u w) * H w) z‖ + ‖deriv H z‖) := by
  have hd : windowDenom t ξ (u z) ≠ 0 :=
    norm_pos_iff.mp (ht.trans_le (window_denom_lower ht ht1 hξ hu))
  have hb : DifferentiableAt ℂ (windowBlaschke t ξ) (u z) := by
    have hn : HasDerivAt (fun w : ℂ => w-windowNode t ξ) 1 (u z) :=
      (hasDerivAt_id (u z)).sub_const _
    have hh : HasDerivAt (windowDenom t ξ) (0-conj (windowNode t ξ)*1) (u z) :=
      (hasDerivAt_const (u z) (1:ℂ)).sub ((hasDerivAt_id (u z)).const_mul _)
    exact (hn.div hh hd).differentiableAt
  have a := recover_coordinate hud hb hHd (window_blaschke_le_one ht ht1 hξ hu)
  rw [mul_assoc,norm_mul] at a
  have b := window_blaschke_deriv_lower ht ht1 hC hξ hu hw
  have q := (mul_le_mul_of_nonneg_right b (norm_nonneg (deriv u z * H z))).trans a
  rw [one_div,mul_comm (( (1+C)^2*t)⁻¹),← div_eq_mul_inv] at q
  exact (div_le_iff₀ (by positivity)).mp q |>.trans_eq (mul_comm _ _)
end PolydiscLean
