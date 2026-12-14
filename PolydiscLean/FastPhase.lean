import PolydiscLean.DiscFlowJensen
open MeasureTheory Filter Set AddCircle
open scoped Topology
namespace PolydiscLean
noncomputable section

structure FastPhase (X : Type) [NormedAddCommGroup X] where
  phase : X →+ Circle1
  continuous : Continuous phase
  lift : ℝ → X
  zero : lift 0 = 0
  cont : Continuous lift
  right : ∀ t, phase (lift t) = (t : Circle1)

def fastCircle : FastPhase Circle1 where
  phase := AddMonoidHom.id _
  continuous := continuous_id
  lift := fun t => (t : Circle1)
  zero := by simp
  cont := AddCircle.continuous_mk' (1:ℝ)
  right := fun _ => rfl

def fastPair : FastPhase Torus2 where
  phase := { toFun := fun z => z.1 + z.2
             map_zero' := by simp
             map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add]; abel }
  continuous := continuous_fst.add continuous_snd
  lift := fun t => ((t : Circle1),0)
  zero := by simp
  cont := (AddCircle.continuous_mk' (1:ℝ)).prodMk continuous_const
  right := fun t => add_zero _

namespace FastPhase
variable {X : Type} [NormedAddCommGroup X] (P : FastPhase X)

def wave (n : ℕ) (x : X) := n • P.phase x

theorem wave_cont (n : ℕ) : Continuous (P.wave n) :=
  P.continuous.const_smul n

theorem small_shift {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Circle1, ∃ z : X, ‖z‖ < δ ∧ P.wave n z = y := by
  have hc : ContinuousAt P.lift 0 := P.cont.continuousAt
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp hc δ hd
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
    eventually_gt_atTop 0] with n hn hn'
  intro y
  let t := arcRepresentative y / (n:ℝ)
  obtain ⟨hy,hy'⟩ := arcRepresentative_mem y
  have ht : |t| < ε := by
    rw [abs_of_nonneg (div_nonneg hy (by positivity))]
    exact (div_le_div_of_nonneg_right hy' (by positivity)).trans_lt hn
  refine ⟨P.lift t,?_,?_⟩
  · simpa [P.zero] using h (show dist t 0 < ε by simpa [Real.dist_eq] using ht)
  · rw [wave,P.right,← QuotientAddGroup.mk_nsmul,nsmul_eq_mul,
      show n*t = arcRepresentative y by unfold t; field_simp,arcRepresentative_coe]

end FastPhase
end
end PolydiscLean

