import PolydiscLean.DiscEnvJoin
import PolydiscLean.HolomorphicPolynomialApprox
open MeasureTheory Set Metric Filter
open scoped Topology Polynomial
namespace PolydiscLean
noncomputable section

theorem discEval_one (P : MvPolynomial (Fin 1) ℂ) :
    ∃ p : ℂ[X], ∀ z, MvPolynomial.eval (fun _ => z) P = p.eval z := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,by simp⟩
  | add f g h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q,by simp [hp,hq]⟩
  | mul_X f j h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨p*Polynomial.X,by simp [hp]⟩

theorem discRadialPoly {f : ℂ → DiscPoint} (hf : DifferentiableOn ℂ f unitDisc)
    {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (he : 0 < ε) :
    ∃ p, DiscPoly p ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → dist (f (r*z)) (p z) < ε := by
  have h (j : Fin 2) : ∃ P : ℂ[X], ∀ z : ℂ, ‖z‖ ≤ 1 →
      dist (f (r*z) j) (P.eval z) < ε := by
    have hd : DifferentiableOn ℂ (fun z => f z j) unitDisc :=
      (differentiable_apply j : Differentiable ℂ (fun w : DiscPoint => w j)).comp_differentiableOn hf
    have ha : AnalyticOnNhd ℂ (fun w : Fin 1 → ℂ => f (w 0) j) (polydisc 1) :=
      fun w hw => (hd.analyticOnNhd (isOpen_lt continuous_norm continuous_const) _ (hw 0)).comp
        (f := fun w : Fin 1 → ℂ => w 0) ((ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ).analyticAt w)
    obtain ⟨Q,hQ⟩ := holomorphic_dilation_uniform_mvPolynomial ha hr hr'
    obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hQ ε he).exists
    obtain ⟨P,hP⟩ := discEval_one (Q n)
    refine ⟨P,fun z hz => ?_⟩
    rw [← hP]
    exact hn (fun _ => z) (fun _ => hz)
  choose P hP using h
  refine ⟨fun z j => (P j).eval z,fun j => ⟨P j,fun _ => rfl⟩,fun z hz => ?_⟩
  rw [dist_eq_norm]
  exact (pi_norm_lt_iff he).mpr fun j => by simpa only [dist_eq_norm,Pi.sub_apply] using hP j z hz

end
end PolydiscLean

