import PolydiscLean.FaceDelete
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d k : ℕ}

def coordProj {α : Type} (e : Fin k ↪ Fin d) (w : Fin d → α) := fun i => w (e i)

theorem coordProj_measurable {α : Type} [MeasurableSpace α] (e : Fin k ↪ Fin d) :
    Measurable (coordProj (α := α) e) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)

theorem coordProj_preserving (e : Fin k ↪ Fin d) :
    MeasurePreserving (coordProj e) (torusMeasure d) (torusMeasure k) := by
  refine ⟨coordProj_measurable e, ?_⟩
  have hin := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin d => haar1)
    (X := fun _ (u : Circle1) => u) (fun _ => aemeasurable_id)
  have h := (hin.precomp e.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  have he (i : Fin k) : (torusMeasure d).map (fun w => w (e i)) = haar1 :=
    (measurePreserving_eval (fun _ : Fin d => haar1) (e i)).map_eq
  exact h.trans (congrArg Measure.pi (funext he))

theorem coordProj_hardy (e : Fin k ↪ Fin d) (P : MvPolynomial (Fin k) ℂ)
    {p : ℝ} (hp : 0 < p) :
    polyHardy p (fun w => MvPolynomial.eval w (MvPolynomial.rename e P)) =
      polyHardy p (fun w => MvPolynomial.eval w P) := by
  have h := differentiable_mvPolynomial_eval (MvPolynomial.rename e P)
  have g := differentiable_mvPolynomial_eval P
  rw [hardy_closed_boundary h.differentiableOn h.continuous.continuousOn hp,
    hardy_closed_boundary g.differentiableOn g.continuous.continuousOn hp]
  simp_rw [ray_one_eq_boundaryValues, MvPolynomial.eval_rename]
  have hm : Measurable (fun u : Torus k => ‖MvPolynomial.eval (boundaryValues u) P‖ₑ ^ p) :=
    (g.continuous.measurable.comp (measurable_boundaryValues k)).eNorm.pow_const _
  exact (coordProj_preserving e).lintegral_comp hm

abbrev coordMeasure (μ : Measure (Fin d → ℂ)) (e : Fin k ↪ Fin d) := μ.map (coordProj e)

theorem coordMeasure_lower (μ : Measure (Fin d → ℂ)) (e : Fin k ↪ Fin d)
    {p : ℝ} (hp : 0 < p) (t : ℝ) :
    polynomialCollarPower (coordMeasure μ e) p t ≤ polynomialCollarPower μ p t := by
  refine iSup_le fun Q => ?_
  let R : {P : MvPolynomial (Fin d) ℂ // polyHardy p (fun z => MvPolynomial.eval z P) ≤ 1} :=
    ⟨MvPolynomial.rename e Q.val,(coordProj_hardy e Q.val hp).trans_le Q.property⟩
  refine le_iSup_of_le R ?_
  have hm : Measurable (fun w => ‖MvPolynomial.eval w Q.val‖ₑ ^ p) :=
    (mvPoly_eval_continuous Q.val).measurable.eNorm.pow_const _
  unfold coordMeasure
  rw [setLIntegral_map (measurableSet_polydiscCollar k t) hm (coordProj_measurable e)]
  simp only [R,MvPolynomial.eval_rename]
  have hs : coordProj e ⁻¹' polydiscCollar k t ⊆ polydiscCollar d t := by
    rintro w ⟨i,hi⟩
    exact ⟨e i,hi⟩
  exact lintegral_mono' (Measure.restrict_mono hs le_rfl) le_rfl

end
end PolydiscLean
