import PolydiscLean.StepError
open MeasureTheory Filter Set
open scoped Topology
namespace PolydiscLean
noncomputable section
namespace PhaseProfile

def angularLaw (P : PhaseProfile) (H : PhaseData) (B K i : ℕ) : ℕ → Torus2 → ℝ
  | 0 => fun _ => 1
  | k+1 => P.stepOp H B K i k (angularLaw P H B K i k)

variable (P : PhaseProfile)

theorem angularLaw_cont (H : PhaseData) {B : ℕ} (hb : 1 ≤ B) (K i k : ℕ) :
    Continuous (P.angularLaw H B K i k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact H.transport_continuous P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k) ih

theorem angular_error (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ (H : PhaseData) (R : ℝ) (S : Set Torus2), AngleControl H η R S →
    ∀ᶠ B : ℕ in atTop, ∀ K i : ℕ, ∀ z : Torus2,
      |P.angularLaw H B K i k z - P.partialWeight B K i k z| ≤ ε := by
  induction k generalizing ε with
  | zero =>
    exact Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ _ _ _ => by
      simpa [angularLaw,partialWeight] using he.le
  | succ k ih =>
    filter_upwards [ih (show 0 < ε/4 by positivity),P.step_error k (half_pos he)] with η h₁ h₂
    intro H R S h
    filter_upwards [h₁ H R S h,h₂ H R S h,eventually_ge_atTop 1] with B hB hB' hb
    intro K i z
    have hm := path_pos hb K i k
    have hn := path_pos hb K (2^K-1-i) k
    have hi := H.term_integrable P hm hn (P.angularLaw_cont H hb K i k) z
    have hj := H.term_integrable P hm hn (P.partialWeight_cont B K i k) z
    have hl := H.transport_lipschitz P _ _ (hB K i) z hi hj
    rw [angularLaw]
    refine (abs_sub_le _ (P.stepOp H B K i k (P.partialWeight B K i k) z) _).trans ?_
    exact (add_le_add hl (hB' K i z)).trans (by linarith)

theorem eq_close (K : ℕ) :
    ∃ H : PhaseData, ∀ᶠ B : ℕ in atTop, ∀ i : ℕ, ∀ z : Torus2,
      |P.angularLaw H B K i K z - ‖weight B K i P.c z‖| ≤ 1/100 := by
  obtain ⟨η,hη,h⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    (P.angular_error K (by norm_num : (0:ℝ)<1/100))).exists
  obtain ⟨H,R,S,hS⟩ := angle_control_exists (show 0 < η from hη)
  refine ⟨H,?_⟩
  filter_upwards [h H R S hS] with B hb
  intro i z
  rw [P.path_product]
  exact hb K i z

end PhaseProfile
end
end PolydiscLean
