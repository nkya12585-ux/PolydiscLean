import PolydiscLean.GlueCollar
import Mathlib.Analysis.Complex.Schwarz
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem gluePoint_ray (x : Torus 2) : ray x 1 = pairPoint (x 0,x 1) := by
  rw [ray_one_eq_boundaryValues]
  funext i
  fin_cases i <;> rfl

theorem glue_enorm_le {a : ℂ} (ha : ‖a‖ ≤ 1) : ‖a‖ₑ ≤ 1 := by
  simpa only [ofReal_norm,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha

theorem glue_enorm_sub (a b c : ℂ) : ‖a-b‖ₑ ≤ ‖a-c‖ₑ + ‖b-c‖ₑ := by
  rw [← edist_eq_enorm_sub,← edist_eq_enorm_sub,← edist_eq_enorm_sub,edist_comm b c]
  exact edist_triangle _ _ _

namespace GlueRun
variable (G : GlueRun)

def trace (x : Torus 2) := G.W (x 0,x 1)
def coord (j : Fin 2) (n : ℕ) (w : DiscPoint) := (G.step n).p w j

theorem trace_meas : Measurable G.trace :=
  G.measurable.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

theorem trace_map : (torusMeasure 2).map G.trace = G.law := by
  have h : MeasurePreserving MeasurableEquiv.finTwoArrow (torusMeasure 2) haar2 :=
    measurePreserving_finTwoArrow haar1
  change (torusMeasure 2).map (G.W ∘ MeasurableEquiv.finTwoArrow) = haar2.map G.W
  rw [← Measure.map_map G.measurable h.measurable,h.map_eq]

theorem coord_diff (j n) : Differentiable ℂ (G.coord j n) :=
  differentiable_pi.mp (G.step n).poly.diff j

theorem coord_ray (j n x) : ‖G.coord j n (ray x 1)‖ₑ ≤ 1 := by
  rw [gluePoint_ray]
  exact glue_enorm_le ((norm_le_pi_norm _ j).trans ((G.step n).range (x 0,x 1)).le)

theorem coord_limit (j x) : Tendsto (fun n => G.coord j n (ray x 1)) atTop (𝓝 (G.trace x j)) := by
  simp_rw [gluePoint_ray]
  exact tendsto_pi_nhds.mp (G.tendsto (x 0,x 1)) j

def error (j : Fin 2) (n : ℕ) :=
  ∫⁻ x, ‖G.coord j n (ray x 1) - G.trace x j‖ₑ ∂torusMeasure 2

theorem error_zero (j : Fin 2) : Tendsto (G.error j) atTop (𝓝 0) := by
  have hm (n) : Measurable (fun x : Torus 2 => G.coord j n (ray x 1)) := by
    simp_rw [gluePoint_ray]
    exact (G.coord_diff j n).continuous.measurable.comp (pairPoint_cont.measurable.comp
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
  have ht := tendsto_lintegral_of_dominated_convergence (μ := torusMeasure 2)
    (F := fun n x => ‖G.coord j n (ray x 1) - G.trace x j‖ₑ) (f := fun _ => 0)
    (fun _ => 1+1) (fun n => ((hm n).sub ((measurable_pi_apply j).comp G.trace_meas)).enorm)
    (fun n => Eventually.of_forall fun x => by
      have h1 : ‖G.trace x j‖ₑ ≤ 1 :=
        glue_enorm_le ((norm_le_pi_norm _ j).trans (G.inside (x 0,x 1)).le)
      simpa using (glue_enorm_sub (G.coord j n (ray x 1)) (G.trace x j) 0).trans
        (by simpa using add_le_add (G.coord_ray j n x) h1 : _ ≤ (1:ℝ≥0∞)+1))
    (by simp) (Eventually.of_forall fun x => by
      simpa using ((G.coord_limit j x).sub (tendsto_const_nhds (x := G.trace x j))).enorm)
  rw [lintegral_zero] at ht
  exact ht

end GlueRun
end
end PolydiscLean


