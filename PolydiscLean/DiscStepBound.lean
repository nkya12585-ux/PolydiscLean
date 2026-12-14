import PolydiscLean.DiscStepTerm
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

namespace PhaseData
variable (H : PhaseData) (P : PhaseProfile) {M N : ℤ}

theorem stepTerm_bound {g f : Torus2 → ℝ} (hg : Continuous g) (hf : Continuous f)
    (hp : ∀ z, 0 ≤ g z) (z : Torus2) (y : ℝ)
    (h : ∀ a, y ≤ ∫ u, f (z + H.shift M N a u) ∂haar1) :
    g z * y ≤ ∫ b, H.stepTerm P M N g f z b ∂haar2 := by
  have hi : Integrable (H.stepTerm P M N g f z) (haar1.prod haar1) := by
    obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have hm : Measurable (H.stepTerm P M N g f z) :=
      (measurable_const.mul (P.cont.measurable.comp (measurable_const.add measurable_fst))).mul
        (hf.measurable.comp (measurable_const.add (H.shift_measurable M N)))
    refine Integrable.mono' (integrable_const (‖g z‖*2*D)) hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun b => ?_
    rw [stepTerm,norm_mul,norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (P.bounds _).2 (norm_nonneg _))
      (hD _ (mem_univ _)) (norm_nonneg _) (by positivity)
  have hj : Continuous (fun a : Circle1 => g z * P.F (treePhase M N z + a) * y) :=
    (continuous_const.mul (P.cont.comp (continuous_const.add continuous_id))).mul continuous_const
  have he : (∫ a : Circle1, g z * P.F (treePhase M N z + a) * y ∂haar1) = g z * y := by
    rw [integral_mul_const,integral_const_mul,phase_sampling_mass,mul_one]
  rw [← he,integral_prod _ hi]
  refine integral_mono (compact_integrable hj) hi.integral_prod_left fun a => ?_
  simp only [stepTerm,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h a) (mul_nonneg (hp _) (P.bounds _).1)

end PhaseData
end
end PolydiscLean
