import PolydiscLean.CorKernel
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

variable {d : ℕ}

def facePoly (j : Fin (d+1)) (P : MvPolynomial (Fin (d+1)) ℂ) (z : ℂ) :=
  (slicePoly j P).eval (MvPolynomial.C z)

theorem facePoly_eval (j : Fin (d+1)) (P : MvPolynomial (Fin (d+1)) ℂ) (z : ℂ)
    (w : Fin d → ℂ) :
    MvPolynomial.eval w (facePoly j P z) = MvPolynomial.eval (j.insertNth z w) P := by
  rw [slicePoly_eval j P,Fin.insertNth_apply_same,Fin.removeNth_insertNth]
  unfold facePoly
  rw [Polynomial.eval_map,← Polynomial.eval₂_hom]
  simp only [MvPolynomial.eval_C]

theorem facePoly_diff (j : Fin (d+1)) (P : MvPolynomial (Fin (d+1)) ℂ)
    (w : Fin d → ℂ) :
    Differentiable ℂ (fun z => MvPolynomial.eval (j.insertNth z w) P) := by
  have h (z : ℂ) : MvPolynomial.eval (j.insertNth z w) P =
      ((slicePoly j P).map (MvPolynomial.eval w)).eval z := by
    rw [slicePoly_eval j P,Fin.insertNth_apply_same,Fin.removeNth_insertNth]
  simp_rw [h]
  exact Polynomial.differentiable _

theorem facePoly_continuous (j : Fin (d+1)) (P : MvPolynomial (Fin (d+1)) ℂ) :
    Continuous (fun x : Circle1 × (Fin d → ℂ) =>
      MvPolynomial.eval (j.insertNth (boundaryPoint x.1) x.2) P) := by
  refine (mvPoly_eval_continuous P).comp (continuous_pi fun k => ?_)
  by_cases hk : k = j
  · subst k
    simp only [Fin.insertNth_apply_same]
    exact continuous_boundaryPoint.comp continuous_fst
  obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hk
  simp only [Fin.insertNth_apply_succAbove]
  exact (continuous_apply i).comp continuous_snd

theorem facePoly_integral {p : ℝ} (hp : 0 < p) (j : Fin (d+1))
    (P : MvPolynomial (Fin (d+1)) ℂ) :
    (∫⁻ u, polyHardy p (fun w => MvPolynomial.eval w (facePoly j P (boundaryPoint u)))
      ∂haar1) = polyHardy p (fun w => MvPolynomial.eval w P) := by
  have h (u) := differentiable_mvPolynomial_eval (facePoly j P (boundaryPoint u))
  have he (u) := hardy_closed_boundary (h u).differentiableOn (h u).continuous.continuousOn hp
  simp_rw [he,ray_one_eq_boundaryValues,facePoly_eval]
  rw [← mvPoly_hardy_slice_integral hp j P]
  have hm : Measurable (Function.uncurry (fun u (v : Torus d) =>
      ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) (boundaryValues v)) P‖ₑ ^ p)) :=
    ((facePoly_continuous j P).measurable.comp (measurable_fst.prodMk
      ((measurable_boundaryValues d).comp measurable_snd))).eNorm.pow_const _
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hf := facePoly_diff j P (boundaryValues v)
  exact (hardyPower_eq_boundary_of_continuousOn hp hf.differentiableOn
    hf.continuous.continuousOn).symm

theorem facePoly_majorant {p ρ : ℝ} (hp : 0 < p) (hρ : ρ < 1) (j : Fin (d+1))
    (P : MvPolynomial (Fin (d+1)) ℂ) {w : Fin (d+1) → ℂ} (hw : ‖w j‖ ≤ ρ) :
    ‖MvPolynomial.eval w P‖ₑ ^ p ≤ ENNReal.ofReal (16/(1-ρ)) *
      ∫⁻ u, ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) (j.removeNth w)) P‖ₑ ^ p ∂haar1 := by
  have hf := facePoly_diff j P (j.removeNth w)
  have h := disc_boundary_eval hp hf.differentiableOn hf.continuous.continuousOn (hw.trans_lt hρ)
  rw [Fin.insertNth_self_removeNth] at h
  exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))) le_rfl)

set_option maxHeartbeats 1600000 in
theorem facePoly_projection (μ : Measure (Fin d → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) {p : ℝ} (hp : 0 < p) (j : Fin (d+1))
    (P : MvPolynomial (Fin (d+1)) ℂ) (t : ℝ) :
    (∫⁻ w in polydiscCollar d t, ∫⁻ u,
      ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) w) P‖ₑ ^ p ∂haar1 ∂μ) ≤
      polynomialCollarPower μ p t * polyHardy p (fun w => MvPolynomial.eval w P) := by
  have hm : Measurable (fun x : Circle1 × (Fin d → ℂ) =>
      ‖MvPolynomial.eval (j.insertNth (boundaryPoint x.1) x.2) P‖ₑ ^ p) :=
    (facePoly_continuous j P).measurable.eNorm.pow_const _
  rw [← lintegral_prod_symm _ hm.aemeasurable,lintegral_prod _ hm.aemeasurable,
    ← facePoly_integral hp j P]
  have hmeas : Measurable (fun u => polyHardy p (fun w =>
      MvPolynomial.eval w (facePoly j P (boundaryPoint u)))) := by
    have h (u) := differentiable_mvPolynomial_eval (facePoly j P (boundaryPoint u))
    have he (u) := hardy_closed_boundary (h u).differentiableOn (h u).continuous.continuousOn hp
    simp_rw [he,ray_one_eq_boundaryValues,facePoly_eval]
    have hh : Measurable (Function.uncurry (fun u (v : Torus d) =>
        ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) (boundaryValues v)) P‖ₑ ^ p)) :=
      hm.comp (f := fun x : Circle1 × Torus d => (x.1,boundaryValues x.2)) (measurable_fst.prodMk ((measurable_boundaryValues d).comp measurable_snd))
    exact hh.lintegral_prod_right
  rw [← lintegral_const_mul _ hmeas]
  refine lintegral_mono fun u => ?_
  have h := polynomial_collar_embedding μ hμ hp t (facePoly j P (boundaryPoint u))
  simp_rw [facePoly_eval] at h ⊢
  exact h

end
end PolydiscLean


