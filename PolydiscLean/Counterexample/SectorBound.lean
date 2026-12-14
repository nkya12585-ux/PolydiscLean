import PolydiscLean.Counterexample.Parseval
open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
theorem bounded_gram (W : Torus2 → ℂ) (hw : Continuous W) (C : ℝ)
    (hb : ∀ z, ‖W z‖ ≤ C) (S : Finset Index2) (f : Index2 → ℂ) :
    ‖∫ z, W z * (poly S f z * conj (poly S f z)) ∂haar2‖ ≤
      C * ∑ u ∈ S, ‖f u‖^2 := by
  have hp := cont_poly S f
  rw [← parseval2, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono
  · exact (hw.mul (hp.mul hp.star)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (hp.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  intro z
  simp only [norm_mul, RCLike.norm_conj, pow_two]
  exact mul_le_mul_of_nonneg_right (hb z) (by positivity)

theorem sector_one {B D : ℕ} (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2)
    (S : Finset Index2) (f : Index2 → ℂ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, 2*|v.1-u.1| < pathFreq B K i r ∨
      2*|v.2-u.2| < pathFreq B K (2^K-1-i) r) :
    ‖∫ z, weight B K i c z * (poly S f z * conj (poly S f z)) ∂haar2‖ ≤
      2^r * ∑ u ∈ S, ‖f u‖^2 := by
  rw [sector_identity hB K i r c S f hs]
  exact bounded_gram _ (cont_variable _ _ _ _) _ (trim_bound B K i r c hc hF) S f
end PolydiscLean
