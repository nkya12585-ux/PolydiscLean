import PolydiscLean.Counterexample.Gram
open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
theorem moment_one (u v : Index2) :
    moment (fun _ => 1) u v = if v = u then 1 else 0 := by
  simp only [moment,one_mul]
  split
  · subst v
    simp only [sub_self,neg_zero,char2_origin]
  · rename_i h
    apply haar_char2
    by_contra! e
    exact h (Prod.ext (by omega) (by omega))

theorem parseval2 (S : Finset Index2) (f : Index2 → ℂ) :
    (∫ z, ‖poly S f z‖^2 ∂haar2) = ∑ u ∈ S, ‖f u‖^2 := by
  have h := gram (W := fun _ => 1) continuous_const S S f f
  simp only [one_mul, moment_one, mul_ite, mul_one, mul_zero, sum_ite_eq', Complex.mul_conj'] at h
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  push_cast
  simpa using h

theorem cont_poly (S : Finset Index2) (f : Index2 → ℂ) : Continuous (poly S f) :=
  continuous_finsetSum _ fun _u _ => continuous_const.mul (char2_cont _ _)

theorem trim_bound {D : ℕ} (B K i r : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2) (z : Torus2) :
    ‖variableWeight B K i (trim K r c) z‖ ≤ (2:ℝ)^r := by
  let s := (univ : Finset (Fin K)).filter (fun j => j.val < r)
  have cs : s.card ≤ r := by
    apply le_trans (b := (range r).card)
    · exact card_le_card_of_injOn Fin.val
        (fun j hj => mem_range.mpr (mem_filter.mp hj).2) Fin.val_injective.injOn
    · simp
  unfold variableWeight
  rw [← prod_filter_of_ne (p := fun j : Fin K => j.val < r) (by
    intro j _ hn
    by_contra h
    exact hn (trim_factor K r c hc j (le_of_not_gt h) _ _ z))]
  rw [norm_prod]
  apply le_trans (b := ∏ _j ∈ s, (2:ℝ))
  · apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [trim,h,true_or,ite_true]
    exact hF _ _ z
  · rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) cs
end PolydiscLean
