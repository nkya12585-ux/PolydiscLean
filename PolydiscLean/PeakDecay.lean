import PolydiscLean.WindowPeak
open scoped ComplexConjugate
namespace PolydiscLean

theorem distance_denom {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ξ u : ℂ}
    (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) :
    ‖u-ξ‖ ≤ 2 * ‖windowDenom t ξ u‖ := by
  have e : conj ξ * ξ = 1 := by norm_num [Complex.conj_mul',hξ]
  have eq : conj ξ * (ξ-u) = windowDenom t ξ u - (t:ℂ) * (conj ξ*u) := by
    rw [mul_sub,e,windowDenom,windowNode,map_mul,Complex.conj_ofReal]
    push_cast
    ring
  have h := congrArg norm eq
  rw [norm_mul,Complex.norm_conj,hξ,one_mul,norm_sub_rev ξ u] at h
  rw [h]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,hξ,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have htu := mul_le_of_le_one_right ht.le hu
  have hl := window_denom_lower ht ht1 hξ hu
  linarith

theorem peak_decay {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ξ u : ℂ}
    (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) (L : ℕ) :
    ‖windowPeak t ξ u L‖ ≤ (3*t/(t+‖u-ξ‖))^L := by
  rw [windowPeak,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply pow_le_pow_left₀ (by positivity)
  have hD := window_denom_lower ht ht1 hξ hu
  apply (div_le_div_iff₀ (ht.trans_le hD) (by positivity)).mpr
  have q := distance_denom ht ht1 hξ hu
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hD q) ht.le]
end PolydiscLean
