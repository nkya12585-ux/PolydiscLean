import PolydiscLean.PathMoment
import PolydiscLean.TreeProbabilityEmbedding
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

theorem reverse_index_div {i m n : ℕ} (hm : 0 < m) (hi : i < n*m) :
    (n*m-1-i)/m = n-1-i/m := by
  have hq : i/m < n := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have h₁ := Nat.div_mul_le_self i m
  have h₂ := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (i/m))
  have he : (n-1-i/m)*m + m + i/m*m = n*m := by
    rw [← Nat.succ_mul,← Nat.add_mul]
    congr 1
    omega
  rw [Nat.succ_mul] at h₂
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

namespace PhaseProfile
variable (P : PhaseProfile)

theorem path_node {K i j : ℕ} (B : ℕ) (hi : i < 2^K) (hj : j < K) (z : Torus2) :
    P.node B K (j+1) (i/2^(K-(j+1))) z = P.pathValue B K i j z / 2 := by
  have he : 2^(j+1) * 2^(K-(j+1)) = (2:ℕ)^K := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  have hr := reverse_index_div (i := i) (n := 2^(j+1)) (m := 2^(K-(j+1)))
    (by positivity) (he.symm ▸ hi)
  rw [he] at hr
  simp only [node,pathValue,pathFreq,pathRank,min_eq_left (show j+1 ≤ K from hj),Nat.sub_eq_zero_of_le (show j+1 ≤ K from hj),
    add_zero,Nat.cast_pow,hr]

theorem path_le_event {K i : ℕ} (B : ℕ) (hi : i < 2^K) (z : Torus2) :
    ‖weight B K i P.c z‖ / 2^K ≤ P.event B K z := by
  have hh := treeEvent_path (P.node_range B K) 0 K i z
  rw [treeEvent,mul_one,zero_add,Nat.div_eq_of_lt hi] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [P.path_product]
  have he : (2:ℝ)^K = ∏ _ ∈ range K, (2:ℝ) := by simp
  rw [he,← prod_div_distrib]
  exact prod_congr rfl fun j hj => (P.path_node B hi (mem_range.mp hj) z).symm

theorem node_cont (B K d i : ℕ) : Continuous (P.node B K d i) := by
  unfold node treePhase
  exact (P.cont.comp (((continuous_zsmul _).comp continuous_fst).sub
    ((continuous_zsmul _).comp continuous_snd))).div_const _

theorem event_cont (B K : ℕ) : Continuous (P.event B K) := by
  suffices h : ∀ r d i, Continuous (treeEvent (P.node B K) r d i) from h K 0 0
  intro r
  induction r with
  | zero => exact fun _ _ => continuous_const
  | succ r ih =>
    intro d i
    have h (j : ℕ) := continuous_const (y := (1:ℝ)) |>.sub
      ((P.node_cont B K (d+1) j).mul (ih (d+1) j))
    exact continuous_const.sub ((h (2*i)).mul (h (2*i+1)))

def omegaSet (B K : ℕ) := {z : Torus2 | 1/4 < P.event B K z}

theorem omega_open (B K : ℕ) : IsOpen (P.omegaSet B K) :=
  isOpen_lt continuous_const (P.event_cont B K)

theorem omega_area {B : ℕ} (hb : 2*P.D+2 ≤ B) (K : ℕ) :
    haar2.real (P.omegaSet B K) ≤ 16 / (K+4 : ℝ) := by
  have hi := (P.event_cont B K).integrable_of_hasCompactSupport
    (μ := haar2) (HasCompactSupport.of_compactSpace _)
  have h : (∫ z in P.omegaSet B K, (1/4:ℝ) ∂haar2) ≤
      ∫ z, P.event B K z ∂haar2 := by
    rw [← integral_indicator (P.omega_open B K).measurableSet]
    refine integral_mono ((integrable_const _).indicator (P.omega_open B K).measurableSet) hi ?_
    intro z
    by_cases hz : z ∈ P.omegaSet B K
    · rw [Set.indicator_of_mem hz]
      exact le_of_lt hz
    · rw [Set.indicator_of_notMem hz]
      exact (treeEvent_range (P.node_range B K) K 0 0 z).1
  rw [setIntegral_const,smul_eq_mul] at h
  have := h.trans (P.event_bound hb K)
  rw [div_eq_mul_inv _ ((K:ℝ)+4)] at this ⊢
  linarith

end PhaseProfile
end
end PolydiscLean


