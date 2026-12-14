import PolydiscLean.PolynomialCellCoordinates
import PolydiscLean.RadialTrace
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Add

open MeasureTheory Finset
namespace PolydiscLean

theorem mvPoly_split_eval {d : ℕ} (j : Fin (d + 1)) (f : MvPolynomial (Fin (d + 1)) ℂ) :
    ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), ∀ w : Fin (d + 1) → ℂ,
      MvPolynomial.eval w f = (P.map (MvPolynomial.eval (j.removeNth w))).eval (w j) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C (MvPolynomial.C c), fun w => ?_⟩
    simp
  | add f g hf hg =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨Q, hQ⟩ := hg
    refine ⟨P + Q, fun w => ?_⟩
    simp [hP w, hQ w]
  | mul_X f k hf =>
    obtain ⟨P, hP⟩ := hf
    by_cases hk : k = j
    · subst hk
      refine ⟨P * Polynomial.X, fun w => ?_⟩
      simp [hP w]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      refine ⟨P * Polynomial.C (MvPolynomial.X i), fun w => ?_⟩
      simp [hP w, Fin.removeNth_apply]

noncomputable def slicePoly {d : ℕ} (j : Fin (d + 1))
    (f : MvPolynomial (Fin (d + 1)) ℂ) : Polynomial (MvPolynomial (Fin d) ℂ) :=
  (mvPoly_split_eval j f).choose

theorem slicePoly_eval {d : ℕ} (j : Fin (d + 1))
    (f : MvPolynomial (Fin (d + 1)) ℂ) (w : Fin (d + 1) → ℂ) :
    MvPolynomial.eval w f =
      ((slicePoly j f).map (MvPolynomial.eval (j.removeNth w))).eval (w j) :=
  (mvPoly_split_eval j f).choose_spec w

theorem slicePoly_coord_deriv {d : ℕ} (j : Fin (d + 1))
    (f : MvPolynomial (Fin (d + 1)) ℂ) (w : Fin (d + 1) → ℂ) :
    fderiv ℂ (fun v : Fin (d + 1) → ℂ => MvPolynomial.eval v f) w (Pi.single j 1) =
      deriv (fun u : ℂ =>
        ((slicePoly j f).map (MvPolynomial.eval (j.removeNth w))).eval u) (w j) := by
  have he : (fun u : ℂ => ((slicePoly j f).map (MvPolynomial.eval (j.removeNth w))).eval u) =
      (fun v : Fin (d + 1) → ℂ => MvPolynomial.eval v f) ∘
        (fun u => Function.update w j u) := by
    have hrem (u : ℂ) : j.removeNth (Function.update w j u) = j.removeNth w := by
      ext i
      exact Function.update_of_ne (Fin.succAbove_ne j i) _ _
    funext u
    rw [Function.comp_apply, slicePoly_eval j f (Function.update w j u),
      Function.update_self, hrem u]
  rw [he]
  have hd : HasDerivAt (fun u => Function.update w j u) (Pi.single j 1) (w j) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst hi
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (w i)
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      exact hasDerivAt_const (w j) (w i)
  have hf := (differentiable_mvPolynomial_eval f (Function.update w j (w j))).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt (w j) hd
  rw [Function.update_eq_self] at hcomp
  exact hcomp.deriv.symm

theorem mvPoly_comp_slice_deriv {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (x : Torus m) {z : ℂ} (hz : z ∈ unitDisc)
    (f : MvPolynomial (Fin (d + 1)) ℂ) :
    deriv (fun w => MvPolynomial.eval (Φ (ray x w)) f) z =
      ∑ j : Fin (d + 1), deriv (fun w => Φ (ray x w) j) z *
        deriv (fun u : ℂ =>
          ((slicePoly j f).map (MvPolynomial.eval (j.removeNth (Φ (ray x z))))).eval u)
          (Φ (ray x z) j) := by
  have hop : IsOpen (polydisc m) := by
    have e : polydisc m = ⋂ k : Fin m, {v : Fin m → ℂ | ‖v k‖ < 1} := by
      ext; simp [polydisc]
    rw [e]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_apply k).norm continuous_const
  have hr : DifferentiableAt ℂ (ray x) z :=
    (differentiable_pi.mpr fun k => differentiable_id.mul_const _).differentiableAt
  have hΦd : DifferentiableAt ℂ (fun w => Φ (ray x w)) z :=
    ((hd _ (ray_maps x hz)).differentiableAt (hop.mem_nhds (ray_maps x hz))).comp z hr
  have hcomp : deriv (fun w => MvPolynomial.eval (Φ (ray x w)) f) z =
      (fderiv ℂ (fun v : Fin (d + 1) → ℂ => MvPolynomial.eval v f) (Φ (ray x z)))
        (deriv (fun w => Φ (ray x w)) z) := by
    have hfd := (differentiable_mvPolynomial_eval f (Φ (ray x z))).hasFDerivAt
    have hd1 : HasDerivAt ((fun v : Fin (d + 1) → ℂ => MvPolynomial.eval v f) ∘
        fun w => Φ (ray x w))
        ((fderiv ℂ (fun v : Fin (d + 1) → ℂ => MvPolynomial.eval v f) (Φ (ray x z)))
          (deriv (fun w => Φ (ray x w)) z)) z :=
      HasFDerivAt.comp_hasDerivAt z hfd hΦd.hasDerivAt
    exact hd1.deriv
  rw [hcomp]
  have hvec : deriv (fun w => Φ (ray x w)) z =
      ∑ j : Fin (d + 1), deriv (fun w => Φ (ray x w) j) z • Pi.single j (1 : ℂ) := by
    ext k
    have hk : deriv (fun w => Φ (ray x w)) z k =
        deriv (fun w => Φ (ray x w) k) z := by
      have hcoord := ((differentiableAt_pi.mp hΦd k).hasDerivAt)
      have heval := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d + 1) => ℂ) k).hasFDerivAt.comp_hasDerivAt z hΦd.hasDerivAt
      exact heval.deriv.symm.trans hcoord.deriv
    rw [hk, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [hvec, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, slicePoly_coord_deriv]

end PolydiscLean
