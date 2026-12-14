import PolydiscLean.DiscTrialShift
import Mathlib.Topology.TietzeExtension
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

theorem discEnv_extend {R ρ : ℝ} (hr : ρ < R) (hr' : 0 < R)
    {F : DiscPoint → ℝ} (hf : Continuous F) :
    ∃ g : DiscPoint → ℝ, Continuous g ∧ ∀ a, ‖a‖ ≤ ρ → g a = discEnv R F a := by
  suffices h : UniformContinuousOn (discEnv R F) (closedBall 0 ρ) by
    let f : C(closedBall (0 : DiscPoint) ρ, ℝ) :=
      ⟨_,continuousOn_iff_continuous_restrict.mp h.continuousOn⟩
    obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall f
    exact ⟨g,g.continuous,fun a ha => DFunLike.congr_fun hg ⟨a,mem_closedBall_zero_iff.mpr ha⟩⟩
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : DiscPoint) R).uniformContinuousOn_of_continuous hf.continuousOn)
      _ (half_pos he)
  obtain ⟨η,hη,hh⟩ := discTrial_shift hr hr' hd
  have aux {a b : DiscPoint} (ha : a ∈ closedBall 0 ρ) (hab : dist a b < η) :
      discEnv R F b < discEnv R F a + ε := by
    obtain ⟨p,hp,hpa⟩ := discEnv_trial ((mem_closedBall_zero_iff.mp ha).trans_lt hr) F (half_pos he)
    obtain ⟨q,hq,hpq⟩ := hh a b (mem_closedBall_zero_iff.mp ha) hab p hp
    have heq : dist (discMean F p) (discMean F q) ≤ ε/2 :=
      discMean_near (hp.1.diff.continuous.comp continuous_boundaryPoint)
        (hq.1.diff.continuous.comp continuous_boundaryPoint) hf fun x =>
          (hu _ (mem_closedBall_zero_iff.mpr (hp.2.2 x).le)
            _ (mem_closedBall_zero_iff.mpr (hq.2.2 x).le) (hpq x)).le
    rw [Real.dist_eq,abs_le] at heq
    linarith [discEnv_le hf hq]
  refine ⟨η,hη,?_⟩
  intro a ha b hb hab
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [aux ha hab,aux hb (dist_comm a b ▸ hab)]

end
end PolydiscLean
