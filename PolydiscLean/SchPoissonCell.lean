import PolydiscLean.SchPoisson
open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem schPoisson_swap {r : ℝ} (x y : Circle1) :
    discPoisson ((r:ℂ)*boundaryPoint y) x = discPoisson ((r:ℂ)*boundaryPoint x) y := by
  have h : ‖boundaryPoint x - (r:ℂ)*boundaryPoint y‖^2 =
      ‖boundaryPoint y - (r:ℂ)*boundaryPoint x‖^2 := by
    have hn (t) : Complex.normSq (boundaryPoint t) = 1 := by
      rw [Complex.normSq_eq_norm_sq,norm_boundaryPoint,one_pow]
    simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_mul,hn,map_mul,
      Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_im]
    ring
  rw [discPoisson,discPoisson,h,norm_mul,norm_mul,norm_boundaryPoint,norm_boundaryPoint]

theorem schPoisson_compare {z w : ℂ} {t : ℝ} (ht : 0 < t)
    (hz : t/2 ≤ 1-‖z‖) (hz' : 1-‖z‖ ≤ t)
    (hw : ‖w‖ = 1-t) (hd : ‖z-w‖ ≤ 6*t) (x : Circle1) :
    discPoisson z x ≤ 338 * discPoisson w x := by
  have ha : t/2 ≤ ‖boundaryPoint x-z‖ := by
    have h := norm_sub_norm_le (boundaryPoint x) z
    rw [norm_boundaryPoint] at h
    exact hz.trans h
  have hb : t ≤ ‖boundaryPoint x-w‖ := by
    have h := norm_sub_norm_le (boundaryPoint x) w
    rw [norm_boundaryPoint,hw] at h
    linarith
  have hc : ‖boundaryPoint x-w‖ ≤ 13*‖boundaryPoint x-z‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (boundaryPoint x) z w]
  have h1 : 1-‖z‖^2 ≤ 2*t := by nlinarith [sq_nonneg (1-‖z‖)]
  have h2 : t ≤ 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have h3 : ‖boundaryPoint x-w‖^2 ≤ 169*‖boundaryPoint x-z‖^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hc 2]
  rw [discPoisson,discPoisson,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) ha) _) (pow_pos (ht.trans_le hb) _)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖boundaryPoint x-w‖),
    mul_le_mul_of_nonneg_left h3 ht.le,
    mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖boundaryPoint x-z‖)]

theorem schPoisson_cell {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) (x : Circle1) :
    discPoisson z x ≤ 338 * discPoisson (schNode i) x := by
  obtain ⟨ha,hb⟩ := schDiscBand hz
  refine schPoisson_compare (scaleWidth_pos _) ha.le hb (schNode_norm _) ?_ x
  have h := discWindow_chord (scaleWidth_le_one _) (dyadicDisc_subset i hz.1)
  have he : ‖schDirection i - schNode i‖ = scaleWidth i.1 := by
    have heq : schDirection i - schNode i = (scaleWidth i.1 : ℂ)*schDirection i := by
      rw [schNode,windowNode]
      push_cast
      ring
    rw [heq,norm_mul,schDirection,norm_boundaryPoint,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (scaleWidth_pos _)]
  refine (norm_sub_le_norm_sub_add_norm_sub z (schDirection i) (schNode i)).trans ?_
  rw [he]
  unfold schDirection
  linarith [mul_lt_mul_of_pos_right Real.pi_lt_four (scaleWidth_pos i.1)]

end
end PolydiscLean

