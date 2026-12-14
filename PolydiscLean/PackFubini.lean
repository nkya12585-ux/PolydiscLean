import PolydiscLean.DiscPoissonSubmean
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem packFubini {g : Torus (d+1) → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂torusMeasure (d+1)) =
      ∫ u : Circle1, ∫ y : Torus d, g (Fin.cons u y) ∂torusMeasure d ∂haar1 := by
  let e : Torus (d+1) ≃ᵐ Circle1 × Torus d :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Circle1) 0
  have hmp : MeasurePreserving e (torusMeasure (d+1)) (haar1.prod (torusMeasure d)) :=
    measurePreserving_piFinSuccAbove (fun _ => haar1) 0
  rw [← hmp.symm.integral_comp']
  have hi := (hmp.symm.integrable_comp_of_integrable (pack_cont_integrable hg))
  erw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun y => by
    have he : e.symm (u,y) = Fin.cons u y := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> rfl
    exact congrArg g he))

theorem packPoisson_cons (w : Fin (d+1) → ℂ) (u : Circle1) (y : Torus d) :
    schPoisson w (Fin.cons u y) = discPoisson (w 0) u * schPoisson (Fin.tail w) y := by
  rw [schPoisson,Fin.prod_univ_succ]
  rfl

theorem packTorus_cons (u : Circle1) (y : Torus d) :
    schTorus (d := d+1) (Fin.cons u y) = Fin.cons (boundaryPoint u) (schTorus y) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> rfl

end
end PolydiscLean
