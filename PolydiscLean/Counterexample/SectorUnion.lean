import PolydiscLean.Counterexample.SectorBound
open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
theorem energy_eq (W : Torus2 → ℂ) (hw : ∀ z, W z = (‖W z‖ : ℂ))
    (P : Torus2 → ℂ) :
    (∫ z, ‖W z‖ * ‖P z‖^2 ∂haar2) =
      ‖∫ z, W z * (P z * conj (P z)) ∂haar2‖ := by
  have e : (fun z => W z * (P z * conj (P z))) =
      fun z => ((‖W z‖ * ‖P z‖^2 : ℝ) : ℂ) := by
    funext z
    rw [Complex.mul_conj',Complex.ofReal_mul,hw z]
    simp
  rw [e,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun z => by positivity))]

theorem energy_add (W P Q : Torus2 → ℂ) (hw : Continuous W)
    (hp : Continuous P) (hq : Continuous Q) :
    (∫ z, ‖W z‖ * ‖P z + Q z‖^2 ∂haar2) ≤
    2 * ((∫ z, ‖W z‖ * ‖P z‖^2 ∂haar2) + ∫ z, ‖W z‖ * ‖Q z‖^2 ∂haar2) := by
  have hi : ∀ R : Torus2 → ℂ, Continuous R →
      Integrable (fun z => ‖W z‖ * ‖R z‖^2) haar2 := fun R h =>
    (hw.norm.mul (h.norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add (hi P hp) (hi Q hq), ← integral_const_mul]
  apply integral_mono (hi _ (hp.add hq)) (((hi P hp).add (hi Q hq)).const_mul _)
  intro z
  simp only [Pi.add_apply]
  rw [← mul_add, mul_left_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P z) (Q z)) 2).trans
  nlinarith [sq_nonneg (‖P z‖ - ‖Q z‖)]
theorem sector_union {B D : ℕ} (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2)
    (hw : ∀ z, weight B K i c z = (‖weight B K i c z‖ : ℂ))
    (S T : Finset Index2) (hd : Disjoint S T) (f : Index2 → ℂ)
    (hs : ∀ u ∈ S, ∀ v ∈ S, 2*|v.1-u.1| < pathFreq B K i r)
    (ht : ∀ u ∈ T, ∀ v ∈ T, 2*|v.2-u.2| < pathFreq B K (2^K-1-i) r) :
    (∫ z, ‖weight B K i c z‖ * ‖poly (S ∪ T) f z‖^2 ∂haar2) ≤
      2^(r+1) * ∑ u ∈ S ∪ T, ‖f u‖^2 := by
  have e : poly (S ∪ T) f = fun z => poly S f z + poly T f z := by
    funext z
    unfold poly
    rw [sum_union hd]
  rw [e,sum_union hd]
  apply (energy_add (weight B K i c) _ _ (cont_variable B K i (fun _ => c)) (cont_poly S f) (cont_poly T f)).trans
  rw [energy_eq _ hw,energy_eq _ hw,pow_succ',mul_assoc,mul_add (2^r : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (sector_one hB K i r c hc hF S f (fun u a v b => Or.inl (hs u a v b)))
    (sector_one hB K i r c hc hF T f (fun u a v b => Or.inr (ht u a v b)))
end PolydiscLean
