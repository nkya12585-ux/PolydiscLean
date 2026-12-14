import PolydiscLean.StartDensity
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

theorem PhaseData.transport_integrable (H : PhaseData) (P : PhaseProfile)
    {M N : ℤ} (hm : 0 < M) (hn : 0 < N) {g : Torus2 → ℝ} (hg : Continuous g) (z : Torus2) :
    Integrable (H.transportTerm P M N g z) haar2 := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable (H.transportTerm P M N g z) :=
    (H.transport_measurable P hm hn hg).comp (f := fun b : Torus2 => (z,b))
      (measurable_const.prodMk measurable_id)
  refine Integrable.mono' (integrable_const (C*2)) hmeas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun b => ?_
  rw [PhaseData.transportTerm,norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
  exact mul_le_mul (hC _ (mem_univ _)) (P.bounds _).2 (P.bounds _).1
    ((norm_nonneg _).trans (hC z (mem_univ _)))

namespace PhaseProfile
variable (P : PhaseProfile) (H : PhaseData)

def flow (B K i : ℕ) (g : Torus2 → ℝ) : ℕ → Torus2 → ℝ
  | 0 => g
  | k+1 => P.stepOp H B K i k (flow B K i g k)

variable {B : ℕ} (hb : 1 ≤ B) (K i : ℕ)
include hb
theorem flow_cont {g : Torus2 → ℝ} (hg : Continuous g) (k : ℕ) :
    Continuous (P.flow H B K i g k) := by
  induction k with
  | zero => exact hg
  | succ k ih => exact H.transport_continuous P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k) ih

theorem flow_mass {g : Torus2 → ℝ} (hg : Continuous g) (k : ℕ) :
    (∫ z, P.flow H B K i g k z ∂haar2) = ∫ z, g z ∂haar2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (H.transport_mass P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k)
      (P.flow_cont H hb K i hg k)).trans ih

theorem flow_bounds {g : Torus2 → ℝ} (hg : Continuous g) (h : ∀ z, g z ∈ Icc (1/4:ℝ) 4)
    (k : ℕ) (z : Torus2) :
    P.flow H B K i g k z ∈ Icc (1/4 * P.angularLaw H B K i k z) (4 * P.angularLaw H B K i k z) := by
  induction k generalizing z with
  | zero => simpa [flow,angularLaw] using h z
  | succ k ih =>
    have hi := H.transport_integrable P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k)
      (P.flow_cont H hb K i hg k) z
    have hj := H.transport_integrable P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k)
      (P.angularLaw_cont H hb K i k) z
    rw [flow,angularLaw,stepOp,PhaseData.transport,PhaseData.transport,← integral_const_mul,
      ← integral_const_mul]
    constructor
    · refine integral_mono (hj.const_mul _) hi fun b => ?_
      rw [PhaseData.transportTerm,PhaseData.transportTerm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih _).1 (P.bounds _).1
    · refine integral_mono hi (hj.const_mul _) fun b => ?_
      rw [PhaseData.transportTerm,PhaseData.transportTerm,← mul_assoc 4]
      exact mul_le_mul_of_nonneg_right (ih _).2 (P.bounds _).1

end PhaseProfile
end
end PolydiscLean
