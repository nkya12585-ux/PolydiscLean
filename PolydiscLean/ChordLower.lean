import PolydiscLean.ArcChord
open scoped ComplexConjugate
namespace PolydiscLean

theorem chord_lower {x y : ℝ} (h : |x-y| ≤ 1/2) :
    4*|x-y| ≤ ‖boundaryPoint (x : Circle1)-boundaryPoint (y : Circle1)‖ := by
  let θ := 2*Real.pi*(x-y)
  have hθ : |θ| ≤ Real.pi := by
    unfold θ
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have e : boundaryPoint (x : Circle1) =
      boundaryPoint (y : Circle1) * Complex.exp (Complex.I * (θ:ℂ)) := by
    rw [boundary_exp,boundary_exp,← Complex.exp_add]
    congr 1
    unfold θ
    push_cast
    ring
  rw [e,← mul_sub_one,norm_mul,show ‖boundaryPoint (y : Circle1)‖ = 1 from Circle.norm_coe _,one_mul]
  have k : ‖Complex.exp (Complex.I * (θ:ℂ))-1‖^2 = 2-2*Real.cos θ := by
    rw [Complex.sq_norm,Complex.normSq_sub]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.normSq_eq_norm_sq,Complex.norm_exp]
    ring
  have hcos := Real.cos_le_one_sub_mul_cos_sq hθ
  have hθ' : θ^2 = 4*Real.pi^2*(x-y)^2 := by unfold θ; ring
  rw [hθ',div_mul_eq_mul_div,show 2*(4*Real.pi^2*(x-y)^2)/Real.pi^2 = 8*(x-y)^2 by
    field_simp [Real.pi_ne_zero] <;> ring] at hcos
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
  rw [k,mul_pow,sq_abs]
  linarith
end PolydiscLean
