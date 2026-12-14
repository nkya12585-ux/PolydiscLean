import PolydiscLean.PackFubini
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 950000 in
theorem packPoisson_submean {d : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin d → ℂ}
    (hw : w ∈ polydisc d) {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    ‖f w‖^p ≤ ∫ x, schPoisson w x * ‖f (schTorus x)‖^p ∂torusMeasure d := by
  induction d with
  | zero =>
    have he (x : Torus 0) : schTorus x = w := Subsingleton.elim _ _
    simp [schPoisson,he]
  | succ d ih =>
    let g := fun z : ℂ => f (Fin.cons z (Fin.tail w))
    let G := fun x => schPoisson w x * ‖f (schTorus x)‖^p
    have hc : Continuous G := (schPoisson_continuous hw).mul
      ((hf.continuous.comp schTorus_continuous).norm.rpow_const (fun _ => Or.inr hp.le))
    have hg : Differentiable ℂ g := by
      refine hf.comp (f := fun z : ℂ => Fin.cons z (Fin.tail w)) (differentiable_pi.mpr ?_)
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact differentiable_id
      · exact differentiable_const _
    have hl := discPoisson_submean (hw 0) hg hp
    have he : g (w 0) = f w := by simp [g]
    rw [he] at hl
    change _ ≤ ∫ x, G x ∂torusMeasure (d+1)
    rw [packFubini hc]
    have hi : Integrable (fun t : Circle1 × Torus d => G (Fin.cons t.1 t.2))
        (haar1.prod (torusMeasure d)) := by
      let e : Torus (d+1) ≃ᵐ Circle1 × Torus d :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Circle1) 0
      have hmp : MeasurePreserving e (torusMeasure (d+1)) (haar1.prod (torusMeasure d)) :=
        measurePreserving_piFinSuccAbove (fun _ => haar1) 0
      refine (hmp.symm.integrable_comp_of_integrable (pack_cont_integrable hc)).congr ?_
      exact ae_of_all _ fun t => congrArg G (show e.symm t = Fin.cons t.1 t.2 by
        funext j; refine Fin.cases ?_ (fun k => ?_) j <;> rfl)
    have hc' : Continuous (fun x => discPoisson (w 0) x * ‖g (boundaryPoint x)‖^p) :=
      (continuous_discPoisson (hw 0)).mul
        ((hg.continuous.comp continuous_boundaryPoint).norm.rpow_const (fun _ => Or.inr hp.le))
    refine hl.trans (integral_mono (hc'.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hi.integral_prod_left ?_)
    intro x
    let H := fun v : Fin d → ℂ => f (Fin.cons (boundaryPoint x) v)
    have hd : Differentiable ℂ H := by
      refine hf.comp (f := fun v : Fin d → ℂ => Fin.cons (boundaryPoint x) v) (differentiable_pi.mpr ?_)
      intro i
      exact Fin.cases (differentiable_const (boundaryPoint x)) (fun j => differentiable_apply j) i
    have ht := ih (w := Fin.tail w) (fun j => hw j.succ) hd
    refine (mul_le_mul_of_nonneg_left ht (discPoisson_pos (hw 0) x).le).trans_eq ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by simp only [G,packPoisson_cons,packTorus_cons,
      H,mul_assoc])

end
end PolydiscLean
