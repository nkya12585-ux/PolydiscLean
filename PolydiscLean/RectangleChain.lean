import PolydiscLean.DiscCarleson
import PolydiscLean.ChainPowers
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem chain_weighted_upper {ι : Type*} [Fintype ι] (t w B : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ B i)
    (h : ∀ i, 0 < w i → ∀ S : Finset ι, (∀ j ∈ S, t i ≤ t j) → ∑ j ∈ S, w j ≤ B i)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑ i, w i) ^ q ≤ q * ∑ i, w i * B i ^ (q-1) := by
  classical
  suffices ∀ S : Finset ι, (∑ i ∈ S, w i) ^ q ≤ q * ∑ i ∈ S, w i * B i ^ (q-1) from
    this Finset.univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs,Real.zero_rpow (by linarith : q ≠ 0)]
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S t hs
    have hih := ih _ (Finset.erase_ssubset hi)
    have hl : w i ≤ ∑ j ∈ S, w j := Finset.single_le_sum (fun j _ => hw j) hi
    have hstep := (chain_power_step (hw i) hl hq).2
    have hu : q * w i * (∑ j ∈ S, w j) ^ (q-1) ≤ q * w i * B i ^ (q-1) := by
      rcases (hw i).eq_or_lt with he|he
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((hw i).trans hl) (h i he S hmin)
        (by linarith)) (mul_nonneg (by linarith) (hw i))
    rw [show (∑ j ∈ S, w j) - w i = ∑ j ∈ S.erase i, w j from
      sub_eq_of_eq_add (Finset.sum_erase_add _ _ hi).symm] at hstep
    rw [← Finset.sum_erase_add S (fun j => w j * B j ^ (q-1)) hi]
    linarith

def arcAncestor {N : ℕ} (a t : Fin N → ℝ) (i k : Fin N) : Prop :=
  t i ≤ t k ∧ dist (a i : Circle1) (a k : Circle1) ≤ (t i+t k)/2

theorem discWindow_arcAncestor {N : ℕ} {a t : Fin N → ℝ} {i k : Fin N}
    (hi : t i ≤ 1) (hk : t k ≤ 1) (hle : t i ≤ t k) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hzi : z ∈ discWindow (a i) (t i)) (hzk : z ∈ discWindow (a k) (t k)) :
    arcAncestor a t i k := by
  have h1 := ((mem_discWindow_iff hi hz).mp hzi).1
  have h2 := ((mem_discWindow_iff hk hz).mp hzk).1
  change (discAngle z : Circle1) ∈ expandedArc (a i) (t i) 1 at h1
  change (discAngle z : Circle1) ∈ expandedArc (a k) (t k) 1 at h2
  rw [expandedArc_ball _ hi,mem_closedBall] at h1
  rw [expandedArc_ball _ hk,mem_closedBall] at h2
  exact ⟨hle,by linarith [dist_triangle (a i:Circle1) (discAngle z:Circle1) (a k:Circle1), dist_comm (a i:Circle1) (discAngle z:Circle1)]⟩

theorem arcAncestor_expand {N : ℕ} {a t : Fin N → ℝ} {i k : Fin N}
    (hi : t i ≤ 1) (h : arcAncestor a t i k) :
    circleArc (a i) (t i) ⊆ expandedArc (a k) (t k) 3 := by
  have he : expandedArc (a k) (t k) 3 = expandedArc (a k) (min (3*t k) 1) 1 := by
    simp [expandedArc]
  rw [he]
  by_cases hk : 3*t k ≤ 1
  · rw [min_eq_left hk,expandedArc_ball _ hk,circleArc_ball _ hi]
    intro u hu
    rw [mem_ball] at hu
    rw [mem_closedBall]
    linarith [dist_triangle u (a i:Circle1) (a k:Circle1),h.1,h.2]
  · rw [min_eq_right (le_of_not_ge hk),expandedArc_full]
    exact subset_univ _

end
end PolydiscLean
