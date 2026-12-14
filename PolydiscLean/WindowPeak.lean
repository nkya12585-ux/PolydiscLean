import PolydiscLean.CoordinateDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def windowNode (t : ℝ) (ξ : ℂ) := ((1-t:ℝ):ℂ) * ξ
def windowDenom (t : ℝ) (ξ u : ℂ) := 1 - conj (windowNode t ξ) * u
def windowPeak (t : ℝ) (ξ u : ℂ) (L : ℕ) := ((t:ℂ) / windowDenom t ξ u)^L
def windowBlaschke (t : ℝ) (ξ u : ℂ) := (u-windowNode t ξ)/windowDenom t ξ u

theorem node_norm {t : ℝ} (ht : t ≤ 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖windowNode t ξ‖ = 1-t := by
  rw [windowNode,norm_mul,hξ,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),mul_one]

theorem window_denom_lower {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ξ u : ℂ}
    (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) : t ≤ ‖windowDenom t ξ u‖ := by
  have h := norm_sub_norm_le (1:ℂ) (conj (windowNode t ξ)*u)
  rw [norm_one,norm_mul,Complex.norm_conj,node_norm ht1 hξ] at h
  unfold windowDenom
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hu)]

theorem window_denom_upper {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ξ u : ℂ}
    (hξ : ‖ξ‖ = 1) : ‖windowDenom t ξ u‖ ≤ t + ‖u-ξ‖ := by
  have e : conj ξ * ξ = 1 := by norm_num [Complex.conj_mul',hξ]
  have id : windowDenom t ξ u = (t:ℂ) - conj (windowNode t ξ) * (u-ξ) := by
    have he : conj (windowNode t ξ) * ξ = (1-t:ℝ) := by
      rw [windowNode,map_mul,Complex.conj_ofReal,mul_assoc,e,mul_one]
    unfold windowDenom
    rw [mul_sub,he]
    push_cast
    ring
  rw [id]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_mul,Complex.norm_conj,node_norm ht1 hξ]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (by linarith))

theorem peak_lower {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C)
    {ξ u : ℂ} (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) (h : ‖u-ξ‖ ≤ C*t) (L : ℕ) :
    (1/(1+C))^L ≤ ‖windowPeak t ξ u L‖ := by
  rw [windowPeak,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hd := window_denom_lower ht ht1 hξ hu
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ (ht.trans_le hd)).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+C)).mpr
  have e := window_denom_upper ht ht1 hξ (u := u)
  linarith

theorem blaschke_deriv {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {ξ u : ℂ}
    (hξ : ‖ξ‖ = 1) (hu : ‖u‖ ≤ 1) :
    deriv (windowBlaschke t ξ) u =
      (1 - (‖windowNode t ξ‖^2 : ℝ)) / windowDenom t ξ u ^ 2 := by
  let a := windowNode t ξ
  have hd : windowDenom t ξ u ≠ 0 := norm_pos_iff.mp (ht.trans_le (window_denom_lower ht ht1 hξ hu))
  have h := ((hasDerivAt_id u).sub_const a).div
    ((hasDerivAt_const u (1:ℂ)).sub ((hasDerivAt_id u).const_mul (conj a))) hd
  change deriv (windowBlaschke t ξ) u = _
  unfold windowBlaschke
  have hdv : deriv (fun w => (w-a)/windowDenom t ξ w) u = _ := h.deriv
  rw [hdv]
  congr 1
  have e := Complex.conj_mul' a
  change 1 * windowDenom t ξ u - (u-a) * (0-conj a * 1) = _
  unfold windowDenom
  change 1 * (1-conj a*u) - (u-a) * (0-conj a*1) = _
  push_cast
  linear_combination -e
end
end PolydiscLean
