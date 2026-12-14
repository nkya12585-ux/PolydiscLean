import PolydiscLean.SignMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset
namespace PolydiscLean
theorem moment_lower (x p : ℝ) (hx : 0 ≤ x) (hp : 0 < p) :
    x ≤ 1/4 + x^2/24 + 24 * (4:ℝ)^p * x^p := by
  have a : 0 ≤ 24 * (4:ℝ)^p * x^p := by positivity
  by_cases l : x ≤ 1/4
  · nlinarith [sq_nonneg x]
  by_cases u : 24 ≤ x
  · nlinarith
  have h := Real.one_le_rpow (show 1 ≤ 4*x by linarith) hp.le
  rw [Real.mul_rpow (by norm_num) hx] at h
  nlinarith [sq_nonneg x]

theorem moment_upper (x p : ℝ) (hx : 0 ≤ x) (hp : 0 < p) (n : ℕ) (hn : p ≤ n) :
    x^p ≤ 1 + x^n := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hp.le).trans (le_add_of_nonneg_right (by positivity))
  · have a := Real.rpow_le_rpow_of_exponent_le h hn
    rw [Real.rpow_natCast] at a
    exact a.trans (le_add_of_nonneg_left (by norm_num))

theorem compare_sum {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h₁ : ∑ i, f i = Fintype.card α) (h₂ : ∑ i, f i ^ 2 ≤ 6 * (Fintype.card α:ℝ))
    (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : p ≤ n)
    (h₃ : ∑ i, f i ^ n ≤ khConst n * (Fintype.card α:ℝ)) :
    (Fintype.card α:ℝ) ≤ 48 * (4:ℝ)^p * ∑ i, f i ^ p ∧
    ∑ i, f i ^ p ≤ (1 + khConst n) * (Fintype.card α:ℝ) := by
  constructor
  · have h := sum_le_sum (s := univ) (fun i _ => moment_lower (f i) p (hf i) hp)
    rw [h₁,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
      ← sum_div,← mul_sum] at h
    linarith
  · have h := sum_le_sum (s := univ) (fun i _ => moment_upper (f i) p (hf i) hp n hn)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
    linarith
end PolydiscLean
