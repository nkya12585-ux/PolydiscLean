import PolydiscLean.TransportContinuous
open MeasureTheory Filter Set
namespace PolydiscLean
noncomputable section

theorem avg_bad_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {S : Set X} (hs : MeasurableSet S)
    (hg : Integrable g μ) (h : ∀ x, |g x| ≤ b) (h' : ∀ x ∉ S, |g x| ≤ a) :
    |∫ x, g x ∂μ| ≤ a + μ.real S * b := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : Integrable (S.indicator (fun _ => b)) μ := (integrable_const _).indicator hs
  refine le_trans (b := ∫ x, a + S.indicator (fun _ => b) x ∂μ)
    (integral_mono hg.norm ((integrable_const _).add hi) ?_) ?_
  · intro x
    dsimp only
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact (h x).trans (le_add_of_nonneg_left ha)
    · rw [indicator_of_notMem hx,add_zero]
      exact h' x hx
  · rw [integral_add (integrable_const _) hi,integral_indicator hs,setIntegral_const,
      smul_eq_mul,integral_const]
    simp

namespace PhaseData
variable (H : PhaseData)

theorem phaseQ_measurable : Measurable (phaseQ H.U H.V) := by
  have he : phaseQ H.U H.V = fun u => phaseAngle H.U u - phaseAngle H.V u := by
    ext u
    unfold phaseQ phaseAngle
    ring
  rw [he]
  exact (phaseAngle_measurable H.hu).sub (phaseAngle_measurable H.hv)

theorem term_integrable (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    {g : Torus2 → ℝ} (hg : Continuous g) (z : Torus2) :
    Integrable (H.transportTerm P M N g z) haar2 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable (H.transportTerm P M N g z) :=
    (H.transport_measurable P hm hn hg).comp (f := fun b : Torus2 => (z,b))
      (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (integrable_const (C*2)) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun b => ?_)
  rw [transportTerm,norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
  exact mul_le_mul (hC _ (mem_univ _)) (P.bounds _).2 (P.bounds _).1
    ((norm_nonneg _).trans (hC z (mem_univ _)))

end PhaseData
end
end PolydiscLean

