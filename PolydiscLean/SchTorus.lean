import PolydiscLean.SchPoisson
open MeasureTheory Finset AddCircle
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem schFourier_nat (n : ℕ) (x : Circle1) : fourier (n : ℤ) x = boundaryPoint x ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]; rfl

theorem schOrthogonal (a b : Fin d → ℕ) :
    (∫ x, schMonomial a (schTorus x) * conj (schMonomial b (schTorus x)) ∂torusMeasure d) =
      if b = a then 1 else 0 := by
  simp only [schMonomial,schTorus,map_prod,← prod_mul_distrib,← schFourier_nat,
    ← fourier_neg,← fourier_add]
  rw [torusMeasure,integral_fintype_prod_eq_prod
    (fun j (x : Circle1) => fourier ((a j : ℤ) + -(b j : ℤ)) x)]
  split
  · subst b
    simp
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ j) (haar_zero (by omega))

theorem schPolynomial_parseval (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    (∫ x, ‖schPolynomial s c (schTorus x)‖^2 ∂torusMeasure d) = ∑ a ∈ s, ‖c a‖^2 := by
  let M := fun a (x : Torus d) => schMonomial a (schTorus x)
  have hc (a) : Continuous (M a) := (schMonomial_diff a).continuous.comp schTorus_continuous
  have h (a b : Fin d → ℕ) : Integrable (fun x =>
      (c a * conj (c b)) * (M a x * conj (M b x))) (torusMeasure d) :=
    (continuous_const.mul ((hc a).mul (hc b).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : Torus d) : ((‖schPolynomial s c (schTorus x)‖^2 : ℝ) : ℂ) =
      ∑ a ∈ s, ∑ b ∈ s, (c a * conj (c b)) * (M a x * conj (M b x)) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj',schPolynomial,map_sum,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul]
    unfold M
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => h a b))]
  refine sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ (fun b _ => h a b)]
  simp only [M,integral_const_mul,schOrthogonal,mul_ite,mul_one,mul_zero,sum_ite_eq',
    if_pos ha,Complex.mul_conj',Complex.ofReal_pow]

end
end PolydiscLean
