import PolydiscLean.DiscJensenStart
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

namespace PhaseData
variable (H : PhaseData) (P : PhaseProfile) {M N : ℤ}

def stepTerm (M N : ℤ) (g f : Torus2 → ℝ) (z b : Torus2) :=
  g z * P.F (treePhase M N z + b.1) * f (z + H.shift M N b.1 b.2)

theorem stepTerm_integrable (M N : ℤ) {g f : Torus2 → ℝ} (hg : Continuous g) (hf : Continuous f) :
    Integrable (Function.uncurry (H.stepTerm P M N g f)) (haar2.prod haar2) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have ht : Continuous (treePhase M N) :=
    ((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd)
  have hm : Measurable (Function.uncurry (H.stepTerm P M N g f)) :=
    ((hg.measurable.comp measurable_fst).mul (P.cont.measurable.comp
      ((ht.measurable.comp measurable_fst).add (measurable_fst.comp measurable_snd)))).mul
        (hf.measurable.comp (measurable_fst.add ((H.shift_measurable M N).comp measurable_snd)))
  refine Integrable.mono' (integrable_const (C*2*D)) hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun w => ?_
  have h0 := (norm_nonneg _).trans (hC w.1 (mem_univ _))
  change ‖H.stepTerm P M N g f w.1 w.2‖ ≤ _
  rw [stepTerm,norm_mul]
  refine mul_le_mul ?_ (hD _ (mem_univ _)) (norm_nonneg _) (by positivity)
  rw [norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
  exact mul_le_mul (hC _ (mem_univ _)) (P.bounds _).2 (P.bounds _).1 h0

theorem stepTerm_mean (hm : 0 < M) (hn : 0 < N) {g f : Torus2 → ℝ}
    (hg : Continuous g) (hf : Continuous f) :
    (∫ z, H.transport P M N g z * f z ∂haar2) =
      ∫ z, ∫ b, H.stepTerm P M N g f z b ∂haar2 ∂haar2 := by
  rw [H.transport_average P hm hn hg hf]
  exact (integral_integral_swap (H.stepTerm_integrable P M N hg hf)).symm

end PhaseData
end
end PolydiscLean
