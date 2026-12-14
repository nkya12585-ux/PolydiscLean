import PolydiscLean.WindowPeak
open scoped ComplexConjugate
namespace PolydiscLean

theorem blaschke_square_identity (a u : ℂ) :
    ‖1 - conj a*u‖^2 - ‖u-a‖^2 = (1-‖a‖^2)*(1-‖u‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_mul,
    Complex.normSq_conj,one_mul,map_mul,Complex.conj_conj]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem window_blaschke_le_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {ξ u : ℂ} (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) :
    ‖windowBlaschke t ξ u‖ ≤ 1 := by
  have hn := node_norm ht1 hξ
  have hd := window_denom_lower ht ht1 hξ hu
  have e := blaschke_square_identity (windowNode t ξ) u
  have h : 0 ≤ (1-‖windowNode t ξ‖^2)*(1-‖u‖^2) := by
    apply mul_nonneg <;> apply sub_nonneg.mpr
    · rw [hn]
      exact pow_le_one₀ (by linarith) (by linarith)
    · exact pow_le_one₀ (norm_nonneg _) hu
  rw [windowBlaschke,norm_div,div_le_one (ht.trans_le hd)]
  change ‖u-windowNode t ξ‖ ≤ ‖1-conj (windowNode t ξ)*u‖
  nlinarith [norm_nonneg (u-windowNode t ξ),norm_nonneg (1-conj (windowNode t ξ)*u)]

theorem window_blaschke_deriv_lower {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hC : 0 < C) {ξ u : ℂ} (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) (h : ‖u-ξ‖ ≤ C*t) :
    1 / ((1+C)^2*t) ≤ ‖deriv (windowBlaschke t ξ) u‖ := by
  have hd := window_denom_lower ht ht1 hξ hu
  have e := window_denom_upper ht ht1 hξ (u := u)
  have p : ‖windowDenom t ξ u‖ ≤ (1+C)*t := by linarith
  have ha : t ≤ 1-(1-t)^2 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  rw [blaschke_deriv ht ht1 hξ hu,norm_div,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,node_norm ht1 hξ,abs_of_nonneg (ht.le.trans ha)]
  have q := pow_le_pow_left₀ (norm_nonneg _) p 2
  apply (le_div_iff₀ (pow_pos (ht.trans_le hd) 2)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  exact q.trans (by
    rw [mul_pow]
    have hmul := mul_le_mul_of_nonneg_right ha (show 0 ≤ (1+C)^2*t by positivity)
    nlinarith) 
end PolydiscLean
