import PolydiscLean.PaddedCoordinates
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Polynomial

open MeasureTheory Finset
namespace PolydiscLean

theorem finite_sum_L2_coordinate_matrix {X I : Type*} [MeasurableSpace X] [Fintype I]
    (μ : Measure X) (φ : I → X → ℂ) (hφ : ∀ i, MemLp (φ i) 2 μ) :
    ∃ n : ℕ, ∃ A : Fin n → I → ℂ, ∀ c : I → ℂ,
      ∑ j, ‖∑ i, A j i * c i‖ ^ 2 = ∫ w, ‖∑ i, c i * φ i w‖ ^ 2 ∂μ := by
  classical
  let v := fun i => (hφ i).toLp (φ i)
  let V := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let bv : I → V := fun i => ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  let b := stdOrthonormalBasis ℂ V
  refine ⟨Module.finrank ℂ V, fun j i => innerSL ℂ (b j) (bv i), ?_⟩
  intro c
  let F : V := ∑ i, c i • bv i
  have he (j : Fin (Module.finrank ℂ V)) :
      (∑ i, innerSL ℂ (b j) (bv i) * c i) = innerSL ℂ (b j) F := by
    simp [F, map_sum, mul_comm]
  simp_rw [he, innerSL_apply_apply, ← b.repr_apply_apply]
  rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
  change ‖(F : Lp ℂ 2 μ)‖ ^ 2 = _
  have facts (s : Finset I) :
      ∃ h : MemLp (∑ i ∈ s, c i • φ i) 2 μ,
        h.toLp (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • v i := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [sum_empty] using
        (show ∃ h : MemLp (0 : X → ℂ) 2 μ, h.toLp 0 = 0 from
          ⟨MemLp.zero, MemLp.toLp_zero _⟩)
    | @insert i s hi ih =>
      obtain ⟨h,he⟩ := ih
      rw [sum_insert hi,sum_insert hi]
      refine ⟨((hφ i).const_smul (c i)).add h,?_⟩
      rw [MemLp.toLp_add ((hφ i).const_smul (c i)) h, MemLp.toLp_const_smul, he]
  obtain ⟨hf, hF⟩ := facts univ
  have e : (F : Lp ℂ 2 μ) = hf.toLp (∑ i, c i • φ i) := by
    simp only [F, Submodule.coe_sum, Submodule.coe_smul, bv]
    exact hF.symm
  rw [e]
  have q := lp_energy hf
  unfold squareEnergy at q
  have hi := hf.integrable_norm_pow (show (2:ℕ) ≠ 0 by decide)
  have hn : 0 ≤ᵐ[μ] (fun w => ‖(∑ i, c i • φ i) w‖ ^ 2) := ae_of_all _ fun _ => sq_nonneg _
  apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (integral_nonneg (fun _ => sq_nonneg _))).mp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi hn
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using q

theorem cell_coordinates_mvPolynomial {d : ℕ} {I : Type*} [Fintype I]
    (center : ℂ) (r : ℝ) (expansionCenter : ℂ) (degree : I → ℕ) (P : I → MvPolynomial (Fin d) ℂ) :
    ∃ n : ℕ, ∃ Q : Fin n → MvPolynomial (Fin d) ℂ, ∀ w,
      ∑ j, ‖MvPolynomial.eval w (Q j)‖ ^ 2 =
        ∫ z in Metric.ball center r,
          ‖∑ i, MvPolynomial.eval w (P i) * (z - expansionCenter) ^ degree i‖ ^ 2 ∂areaMeasure := by
  classical
  let μ := areaMeasure.restrict (Metric.ball center r)
  let φ := fun i (z : ℂ) => (z - expansionCenter) ^ degree i
  obtain ⟨n, A, hA⟩ := finite_sum_L2_coordinate_matrix μ φ
    (fun i => continuous_memLp_cell _ ((continuous_id.sub continuous_const).pow (degree i)) _ _)
  refine ⟨n, fun j => ∑ i, MvPolynomial.C (A j i) * P i, fun w => ?_⟩
  simpa only [φ, map_sum, map_mul, MvPolynomial.eval_C] using
    (hA fun i => MvPolynomial.eval w (P i))


theorem uniform_cell_coordinates_mvPolynomial {d : ℕ} {ι I : Type*}
    [Fintype ι] [Fintype I] (center : ι → ℂ) (r : ι → ℝ) (expansionCenter : ℂ) (degree : I → ℕ)
    (P : ι → I → MvPolynomial (Fin d) ℂ) :
    ∃ n : ℕ, ∃ Q : ι → Fin n → MvPolynomial (Fin d) ℂ, ∀ i w,
      ∑ j, ‖MvPolynomial.eval w (Q i j)‖ ^ 2 =
        ∫ z in Metric.ball (center i) (r i),
          ‖∑ k, MvPolynomial.eval w (P i k) * (z - expansionCenter) ^ degree k‖ ^ 2 ∂areaMeasure := by
  classical
  choose n Q hQ using fun i => cell_coordinates_mvPolynomial (center i) (r i) expansionCenter degree (P i)
  let N := (univ : Finset ι).sup n
  refine ⟨N, fun i j => if h : j.val < n i then Q i ⟨j.val,h⟩ else 0, ?_⟩
  intro i w
  have hi : n i ≤ N := le_sup (f := n) (mem_univ i)
  have hpad (j : Fin N) :
      MvPolynomial.eval w (if h : j.val < n i then Q i ⟨j.val,h⟩ else 0) =
        padCoordinates N (fun k z => MvPolynomial.eval z (Q i k)) j w := by
    unfold padCoordinates
    split <;> simp_all
  simp_rw [hpad]
  exact (padCoordinates_energy hi (fun k z => MvPolynomial.eval z (Q i k)) w).trans (hQ i w)


theorem polynomial_slice_derivative_cell_coordinates {d : ℕ} {ι : Type*} [Fintype ι]
    (center : ι → ℂ) (r : ι → ℝ) (P : Polynomial (MvPolynomial (Fin d) ℂ)) :
    ∃ n : ℕ, ∃ Q : ι → Fin n → MvPolynomial (Fin d) ℂ, ∀ i w,
      ∑ j, ‖MvPolynomial.eval w (Q i j)‖ ^ 2 =
        ∫ z in Metric.ball (center i) (r i),
          ‖deriv (fun u : ℂ => (P.map (MvPolynomial.eval w)).eval u) z‖ ^ 2 ∂areaMeasure := by
  let D := P.derivative
  let k := D.natDegree + 1
  have he (w : Fin d → ℂ) (z : ℂ) :
      deriv (fun u : ℂ => (P.map (MvPolynomial.eval w)).eval u) z =
        ∑ i : Fin k, MvPolynomial.eval w (D.coeff i) * z ^ (i : ℕ) := by
    rw [Polynomial.deriv, Polynomial.derivative_map,
      ← Polynomial.eval₂_eq_eval_map, Polynomial.eval₂_eq_sum_range]
    exact (Fin.sum_univ_eq_sum_range
      (fun i : ℕ => MvPolynomial.eval w (D.coeff i) * z ^ i) k).symm
  obtain ⟨n, Q, hQ⟩ := uniform_cell_coordinates_mvPolynomial center r 0
    (fun i : Fin k => (i : ℕ)) (fun _ i => D.coeff i)
  exact ⟨n, Q, fun i w => by simpa only [he, sub_zero] using hQ i w⟩

end PolydiscLean


