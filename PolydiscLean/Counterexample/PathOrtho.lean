import PolydiscLean.Counterexample.CountPaths
open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
theorem ortho {B D : ℕ} (hB : 2*D+2 ≤ B) (K i : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val*x) (-(m.val*y)) z) = (t : ℂ))
    (S T : Finset Index2) (f g : Index2 → ℂ) (h k h' k' : ℕ)
    (hn : ∀ u ∈ S, 0 ≤ u.1 ∧ 0 ≤ u.2)
    (hs : ∀ u ∈ S, min (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = h ∧
      max (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = k)
    (ht : ∀ u ∈ T, min (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = h' ∧
      max (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = k') :
    ((k < h' ∨ k' < h) →
      (∫ z, weight B K i c z * (poly S f z * conj (poly T g z)) ∂haar2) = 0) ∧
    (∫ z, ‖weight B K i c z‖ * ‖poly S f z‖^2 ∂haar2) ≤
      2^(h+1) * (∫ z, ‖poly S f z‖^2 ∂haar2) := by
  have hw : ∀ z, weight B K i c z = (‖weight B K i c z‖ : ℂ) := by
    intro z
    unfold weight
    rw [norm_prod,Complex.ofReal_prod]
    apply prod_congr rfl
    intro j _
    obtain ⟨t,a,_,e⟩ := hF (pathFreq B K i j) (pathFreq B K (2^K-1-i) j) z
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
  constructor
  · rintro (l|l)
    · exact groups_orthogonal hB K i c S T f g k h' l (fun u a => (hs u a).2) (fun u a => (ht u a).1)
    have e := groups_orthogonal hB K i c T S g f k' h l (fun u a => (ht u a).2) (fun u a => (hs u a).1)
    have q := congrArg (fun x : ℂ => conj x) e
    rw [← integral_conj, map_zero] at q
    rw [← q]
    apply integral_congr_ae
    filter_upwards with z
    simp only [map_mul,starRingEnd_self_apply]
    rw [hw z, Complex.conj_ofReal,mul_comm (conj (poly T g z))]
  · rw [parseval2]
    apply sector_estimate hB K i h c hc _ hw S f hn (fun u a => (hs u a).1)
    intro x y z
    obtain ⟨t,a,b,e⟩ := hF x y z
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
    exact b
end PolydiscLean
