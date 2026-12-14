import PolydiscLean.PositivePoles
open Set
namespace PolydiscLean
noncomputable section

def poleCoord (z : ℂ) := (phasePole 1 z).im

theorem PhaseSpan.realize {R : ℝ} {f : ℝ → ℝ} (hf : PhaseSpan R f) :
    ∃ (U V : ℂ → ℂ) (A : ℝ), PositivePoles U A ∧ PositivePoles V A ∧
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → |poleCoord z| ≤ R →
      (V z).im - (U z).im = (1 + poleCoord z ^ 2) * f (poleCoord z) := by
  induction hf with
  | kernel s hs hb =>
    refine ⟨_,_,_,(PositivePoles.atom 1 norm_one).scale s⁻¹ (by positivity),
      (PositivePoles.atom _ (phaseShift_norm s)).scale s⁻¹ (by positivity),?_⟩
    intro z hz hz' hx
    have h : s*poleCoord z < 1 := by nlinarith [le_abs_self (poleCoord z)]
    have he := (phaseShift_difference hz' (phasePole_boundary norm_one hz) h).2
    change (phasePole (phaseShift s) z).im - (phasePole 1 z).im =
      s * (1+poleCoord z ^ 2) * (1/(1-s*poleCoord z)) at he
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [← mul_sub,he,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
  | scale c hc ih =>
    obtain ⟨U,V,A,hu,hv,h⟩ := ih
    rcases le_total 0 c with h0|h0
    · refine ⟨_,_,_,hu.scale c h0,hv.scale c h0,?_⟩
      intro z hz hz' hx
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      rw [← mul_sub,h z hz hz' hx]
      ring
    · refine ⟨_,_,_,hv.scale (-c) (by linarith),hu.scale (-c) (by linarith),?_⟩
      intro z hz hz' hx
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      linear_combination c * h z hz hz' hx
  | add _ _ ih ik =>
    obtain ⟨U,V,A,hu,hv,h⟩ := ih
    obtain ⟨W,Y,B,hw,hy,k⟩ := ik
    refine ⟨_,_,_,hu.add hw,hv.add hy,?_⟩
    intro z hz hz' hx
    simp only [Complex.add_im]
    linear_combination h z hz hz' hx + k z hz hz' hx

theorem phase_approx_on_interval {R η : ℝ} (hr : 0 < R) (hη : 0 < η) :
    ∃ (U V : ℂ → ℂ) (A : ℝ), 0 < A ∧ PositivePoles U A ∧ PositivePoles V A ∧
    ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → |poleCoord z| ≤ R →
      |((V z).im - (U z).im) / (2 * Real.pi) - 1| < η := by
  let B := 2 * Real.pi
  have hb : 0 < B := by unfold B; positivity
  let ε := η * B / (1+R^2)
  have he : 0 < ε := by unfold ε; positivity
  let g := fun x : ℝ => B / (1+x^2)
  have hg : Continuous g := continuous_const.div (continuous_const.add (continuous_id.pow 2))
    (fun x => by change 1+x^2 ≠ (0:ℝ); positivity)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-R) R g hg.continuousOn _ (half_pos he)
  obtain ⟨f,hf,h⟩ := PhaseApprox.polynomial hr p _ (half_pos he)
  obtain ⟨U,V,A,hu,hv,hf'⟩ := hf.realize
  have h1 := PositivePoles.atom 1 norm_one
  refine ⟨_,_,_,add_pos_of_nonneg_of_pos hu.nonneg zero_lt_one,hu.add h1,hv.add h1,?_⟩
  intro z hz hz' hx
  simp only [Complex.add_im,add_sub_add_right_eq_sub]
  rw [hf' z hz hz' hx]
  let x := poleCoord z
  have h0 : |f x - g x| < ε :=
    (abs_sub_le _ (p.eval x) _).trans_lt (by linarith [h x hx,hp x (abs_le.mp hx)])
  have heq : (1+x^2) * g x = B := by unfold g; field_simp
  have hq : 1+x^2 ≤ 1+R^2 := by
    change |x| ≤ R at hx
    nlinarith [sq_abs x,abs_nonneg x]
  change |(1+x^2)*f x / B - 1| < η
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb,div_lt_iff₀ hb]
  calc
    _ = (1+x^2) * |f x - g x| := by
      rw [show (1+x^2)*f x - B = (1+x^2)*(f x - g x) by rw [mul_sub,heq],abs_mul,abs_of_pos (by positivity : 0 < 1+x^2)]
    _ < (1+R^2)*ε := (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h0 (by positivity))
    _ = _ := by unfold ε; field_simp

end
end PolydiscLean
