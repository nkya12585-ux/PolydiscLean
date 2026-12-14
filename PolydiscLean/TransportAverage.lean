import PolydiscLean.AngularLaw
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

theorem compact_integrable {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace PhaseData
variable (H : PhaseData)

set_option maxHeartbeats 1300000 in
theorem transport_average (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    {g f : Torus2 → ℝ} (hg : Continuous g) (hf : Continuous f) :
    (∫ z, H.transport P M N g z * f z ∂haar2) =
    ∫ b : Torus2, ∫ z, g z * P.F (treePhase M N z + b.1) * f (z + H.shift M N b.1 b.2)
      ∂haar2 ∂haar2 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let L := fun z b => H.transportTerm P M N g z b * f z
  have hi : Integrable (Function.uncurry L) (haar2.prod haar2) := by
    have hmeas : Measurable (Function.uncurry L) :=
      (H.transport_measurable P hm hn hg).mul (hf.measurable.comp measurable_fst)
    refine Integrable.mono' (integrable_const (C*2*D)) hmeas.aestronglyMeasurable ?_
    refine Eventually.of_forall fun w => ?_
    change ‖H.transportTerm P M N g w.1 w.2 * f w.1‖ ≤ _
    have h0 := (norm_nonneg _).trans (hC w.1 (mem_univ _))
    rw [norm_mul]
    refine mul_le_mul ?_ (hD _ (mem_univ _)) (norm_nonneg _) (by positivity)
    rw [transportTerm,norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
    exact mul_le_mul (hC _ (mem_univ _)) (P.bounds _).2 (P.bounds _).1 h0
  simp_rw [H.transport_change P hm hn,transport,← integral_mul_const]
  exact integral_integral_swap hi

theorem transport_mass (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    {g : Torus2 → ℝ} (hg : Continuous g) :
    (∫ z, H.transport P M N g z ∂haar2) = ∫ z, g z ∂haar2 := by
  have h := H.transport_average P hm hn hg (continuous_const (y := (1:ℝ)))
  simp only [mul_one] at h
  rw [h]
  have ht : Continuous (treePhase M N) :=
    ((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd)
  have hi : Integrable (Function.uncurry (fun b : Torus2 => fun z =>
      g z * P.F (treePhase M N z + b.1))) (haar2.prod haar2) :=
    compact_integrable ((hg.comp continuous_snd).mul
      (P.cont.comp ((ht.comp continuous_snd).add (continuous_fst.comp continuous_fst))))
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [integral_const_mul]
  have he : (∫ b : Torus2, P.F (treePhase M N z + b.1) ∂haar2) = 1 := by
    erw [integral_fun_fst (fun x => P.F (treePhase M N z + x)), phase_sampling_mass]
    simp
  rw [he,mul_one]

end PhaseData
end
end PolydiscLean

