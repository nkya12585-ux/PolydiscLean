import PolydiscLean.PhaseUpdate
open MeasureTheory Set
namespace PolydiscLean
noncomputable section

theorem treePhase_sub (M N : ℤ) (x y : Torus2) :
    treePhase M N (x-y) = treePhase M N x - treePhase M N y := by
  simp only [treePhase,Prod.fst_sub,Prod.snd_sub,smul_sub]
  abel

theorem phase_sampling_mass (P : PhaseProfile) (x : Circle1) :
    (∫ a, P.F (x+a) ∂haar1) = 1 := (integral_add_left_eq_self P.F x).trans P.mean

namespace PhaseData
variable (H : PhaseData)

theorem shifted_phase {M N : ℤ} (hm : 0 < M) (hn : 0 < N) (a u : Circle1) (z : Torus2) :
    treePhase M N (z-H.shift M N a u) + a = treePhase M N z +
      ((arcRepresentative a * (1-phaseQ H.U H.V u) : ℝ) : Circle1) := by
  rw [treePhase_sub,H.shift_phase hm hn,mul_sub,mul_one,AddCircle.coe_sub,arcRepresentative_coe]
  abel

def transportTerm (P : PhaseProfile) (M N : ℤ) (g : Torus2 → ℝ) (z : Torus2) (b : Torus2) :=
  g (z - H.shift M N b.1 b.2) * P.F (treePhase M N z +
    ((arcRepresentative b.1 * (1-phaseQ H.U H.V b.2) : ℝ) : Circle1))

def transport (P : PhaseProfile) (M N : ℤ) (g : Torus2 → ℝ) (z : Torus2) :=
  ∫ b, H.transportTerm P M N g z b ∂haar2

theorem transport_change (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    (g f : Torus2 → ℝ) (b : Torus2) :
    (∫ z, g z * P.F (treePhase M N z + b.1) * f (z + H.shift M N b.1 b.2) ∂haar2) =
    ∫ z, H.transportTerm P M N g z b * f z ∂haar2 := by
  rw [← integral_add_right_eq_self
    (fun z => H.transportTerm P M N g z b * f z) (H.shift M N b.1 b.2)]
  simp only [transportTerm,← H.shifted_phase hm hn,add_sub_cancel_right]

theorem transport_lipschitz (P : PhaseProfile) (M N : ℤ)
    {g h : Torus2 → ℝ} {ε : ℝ} (hg : ∀ z, |g z - h z| ≤ ε) (z : Torus2)
    (h₁ : Integrable (H.transportTerm P M N g z) haar2)
    (h₂ : Integrable (H.transportTerm P M N h z) haar2) :
    |H.transport P M N g z - H.transport P M N h z| ≤ 2*ε := by
  unfold transport
  rw [← integral_sub h₁ h₂,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (h₁.sub h₂).norm
  refine le_trans (integral_mono hi (integrable_const (2*ε)) ?_) (by simp)
  intro b
  simp only [Pi.sub_apply,Real.norm_eq_abs,transportTerm,← sub_mul,abs_mul]
  rw [mul_comm,abs_of_nonneg (P.bounds _).1]
  exact mul_le_mul (P.bounds _).2
    (hg _) (abs_nonneg _) (by norm_num)

end PhaseData
end
end PolydiscLean
