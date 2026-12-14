import PolydiscLean.LemmaInsert
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem discUnit_equicont {R ε : ℝ} (hr : 0 < R) (hr' : R < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : DiscPoint, ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y < δ →
      ∀ Q, DiscUnit Q → dist (discSq Q x) (discSq Q y) < ε := by
  classical
  have ht : 0 < ε/3 := by positivity
  obtain ⟨s,_,hs⟩ := discNet hr hr' ht
  have hu := (isCompact_closedBall (0:DiscPoint) R).uniformContinuousOn_of_continuous
    (continuous_pi (fun i : s => discSq_cont i.val)).continuousOn
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuousOn_iff.mp hu _ ht
  refine ⟨δ,hd,fun x y hx hy hxy Q hQ => ?_⟩
  obtain ⟨P,hP,hp⟩ := hs Q hQ
  have hh := h x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy) hxy
  have hh' : dist (discSq P x) (discSq P y) < ε/3 :=
    (dist_le_pi_dist (fun i : s => discSq i.val x) (fun i : s => discSq i.val y)
      ⟨P,hP⟩).trans_lt hh
  have hx' := hp x hx
  have hy' := hp y hy
  rw [Real.dist_eq,abs_lt] at hx' hy' hh' ⊢
  constructor <;> linarith

def GlueSafe (u : Torus2 → DiscPoint) (χ : DiscPoint → ℝ) (δ R : ℝ) :=
  ∀ x y, dist (u x) y ≤ δ → ‖y‖ ≤ R ∧ dist (χ (u x)) (χ y) ≤ 1/100 ∧
    ∀ Q, DiscUnit Q → dist (discSq Q (u x)) (discSq Q y) ≤ 1

theorem glueSafe_exists {u : Torus2 → DiscPoint} (hu : Continuous u)
    (h : ∀ x, ‖u x‖ < 1) {χ : DiscPoint → ℝ} (hc : Continuous χ) :
    ∃ δ R : ℝ, 0 < δ ∧ R < 1 ∧ GlueSafe u χ δ R := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hu.norm.continuousOn
  obtain ⟨R,hr,hr'⟩ := exists_between (h z)
  obtain ⟨d,hd,hh⟩ := discUnit_equicont ((norm_nonneg _).trans_lt hr) hr'
    (by norm_num : (0:ℝ) < 1)
  obtain ⟨e,he,hχ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:DiscPoint) R).uniformContinuousOn_of_continuous hc.continuousOn)
    _ (by norm_num : (0:ℝ) < 1/100)
  have ht := lt_min (lt_min hd he) (sub_pos.mpr hr)
  refine ⟨_,R,half_pos ht,hr',fun x y hy => ?_⟩
  obtain ⟨hl,hb⟩ := lt_min_iff.mp (hy.trans_lt (half_lt_self ht))
  have hx : ‖u x‖ ≤ ‖u z‖ := hz (mem_univ x)
  have hx' := hx.trans hr.le
  have hy' : ‖y‖ ≤ R := by
    rw [dist_comm,dist_eq_norm] at hb
    linarith [norm_sub_norm_le y (u x)]
  exact ⟨hy',(hχ _ (mem_closedBall_zero_iff.mpr hx') _ (mem_closedBall_zero_iff.mpr hy')
    (lt_min_iff.mp hl).2).le,fun Q hQ => (hh _ _ hx' hy' (lt_min_iff.mp hl).1 Q hQ).le⟩

end
end PolydiscLean
