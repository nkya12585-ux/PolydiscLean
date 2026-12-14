import PolydiscLean.PhaseSpan
open Set Complex
namespace PolydiscLean
noncomputable section

def phasePole (a z : ℂ) := (a+z)/(a-z)

theorem phasePole_real (a z : ℂ) : (phasePole a z).re =
    (‖a‖^2 - ‖z‖^2) / ‖a-z‖^2 := by
  rw [phasePole,Complex.div_re,← add_div,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm]
  congr 1
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.normSq_apply]
  ring

theorem phasePole_diff {a : ℂ} (ha : ‖a‖ = 1) : DifferentiableOn ℂ (phasePole a) unitDisc := by
  refine (((differentiable_const a).add differentiable_id).differentiableOn).div
    (((differentiable_const a).sub differentiable_id).differentiableOn) ?_
  intro z hz
  exact sub_ne_zero.mpr (ne_of_apply_ne norm (ha.symm ▸ (show ‖z‖ < 1 from hz) : ‖z‖ < ‖a‖).ne')

theorem phasePole_boundary {a z : ℂ} (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) :
    phasePole a z = (phasePole a z).im * I := by
  have hr : (phasePole a z).re = 0 := by rw [phasePole_real,ha,hz,sub_self,zero_div]
  simpa only [hr,ofReal_zero,zero_add] using (Complex.re_add_im (phasePole a z)).symm

def phaseShift (s : ℝ) := (1 + s*I) / (1 - s*I)

theorem phaseShift_den (s : ℝ) : 1 - (s:ℂ)*I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem phaseShift_norm (s : ℝ) : ‖phaseShift s‖ = 1 := by
  have he : ‖1 + (s:ℂ)*I‖ = ‖1 - (s:ℂ)*I‖ := by
    simpa [sub_eq_add_neg] using Complex.norm_conj (1 - (s:ℂ)*I)
  rw [phaseShift,norm_div,he,div_self (norm_ne_zero_iff.mpr (phaseShift_den s))]

theorem phaseShift_difference {s X : ℝ} {z : ℂ} (hz : z ≠ 1)
    (he : phasePole 1 z = X * I) (hs : s*X < 1) :
    phaseShift s ≠ z ∧ (phasePole (phaseShift s) z).im - (phasePole 1 z).im =
      s * (1+X^2) * (1/(1-s*X)) := by
  have h0 : (1:ℂ)-z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h1 : (1:ℂ) - s*X ≠ 0 := by exact_mod_cast (sub_pos.mpr hs).ne'
  have h2 : (1:ℂ) + z = X*I*(1-z) := (div_eq_iff h0).mp he
  have h3 : (phaseShift s - z) * (1-s*I) = (1-s*(X:ℂ)) * (1-z) := by
    rw [phaseShift,sub_mul,div_mul_cancel₀ _ (phaseShift_den s)]
    linear_combination (s:ℂ) * I * h2 + (s:ℂ)*X*(1-z)*Complex.I_sq
  have h4 : phaseShift s - z ≠ 0 := left_ne_zero_of_mul (h3.symm ▸ (mul_ne_zero h1 h0))
  have h5 : phasePole (phaseShift s) z = ((X:ℂ)+s) / (1-s*X) * I := by
    rw [phasePole,div_eq_iff h4]
    apply mul_right_cancel₀ (phaseShift_den s)
    rw [mul_assoc _ (phaseShift s - z),h3,← mul_assoc, mul_right_comm _ I,
      div_mul_cancel₀ _ h1,phaseShift,add_mul,div_mul_cancel₀ _ (phaseShift_den s)]
    linear_combination h2
  refine ⟨sub_ne_zero.mp h4,?_⟩
  rw [h5,he,show ((X:ℂ)+s) / (1-s*X) = (((X+s)/(1-s*X) : ℝ):ℂ) by push_cast <;> ring]
  simp only [Complex.mul_I_im,Complex.ofReal_re]
  rw [div_sub' (sub_pos.mpr hs).ne',← mul_div_assoc]
  ring

end
end PolydiscLean

