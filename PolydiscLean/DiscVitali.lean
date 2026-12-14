import PolydiscLean.PeakBoundaryMax
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Layercake
open MeasureTheory Set Metric
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem discWindow_expand_inter {a b s t : ℝ} (ht : t ≤ 1) (hs : s ≤ 1)
    (h : t ≤ 2*s) (hi : (circleArc a t ∩ circleArc b s).Nonempty) :
    discWindow a t ⊆ discWindow b (min (5*s) 1) := by
  obtain ⟨x,hx,hy⟩ := hi
  rw [circleArc_ball a ht,mem_ball] at hx
  rw [circleArc_ball b hs,mem_ball] at hy
  have hd : dist (a:Circle1) (b:Circle1) < (t+s)/2 := by
    linarith [dist_triangle (a:Circle1) x (b:Circle1),dist_comm x (a:Circle1)]
  have hs0 := dist_nonneg (x := x) (y := (b:Circle1))
  apply image_mono
  apply prod_mono
  · by_cases he : 5*s ≤ 1
    · rw [min_eq_left he,expandedArc_ball b he,expandedArc_ball a ht]
      intro y hy'
      rw [mem_closedBall] at hy' ⊢
      linarith [dist_triangle y (a:Circle1) (b:Circle1)]
    · rw [min_eq_right (le_of_not_ge he),expandedArc_full]
      exact subset_univ _
  · exact Icc_subset_Icc (sub_le_sub_left (le_min (by linarith) ht) _) le_rfl

theorem disc_window_cover_measure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℂ) {C : ℝ≥0∞} (hC : ∀ a t : ℝ, 0 < t → t ≤ 1 →
      μ (v ⁻¹' discWindow a t) ≤ C * ENNReal.ofReal t)
    (S : Set Circle1) (E : Set X)
    (he : ∀ x ∈ E, ∃ a t : ℝ, 0 < t ∧ t ≤ 1 ∧ v x ∈ discWindow a t ∧ circleArc a t ⊆ S) :
    μ E ≤ (C*5) * haar1 S := by
  classical
  let I := {i : ℝ × ℝ | 0 < i.2 ∧ i.2 ≤ 1 ∧ circleArc i.1 i.2 ⊆ S}
  let B := fun i : ℝ × ℝ => circleArc i.1 i.2
  have ho (i) (hi : i ∈ I) : IsOpen (B i) := by
    unfold B
    rw [circleArc_ball _ hi.2.1]
    exact isOpen_ball
  have hn (i) (hi : i ∈ I) : (B i).Nonempty := by
    unfold B
    rw [circleArc_ball _ hi.2.1]
    exact ⟨_,mem_ball_self (half_pos hi.1)⟩
  obtain ⟨J,hJ,hd,hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B I Prod.snd 2 one_lt_two (fun i hi => hi.1.le) 1 (fun i hi => hi.2.1) hn
  have hc := hd.countable_of_isOpen (fun i hi => ho i (hJ hi)) (fun i hi => hn i (hJ hi))
  letI : Countable J := hc.to_subtype
  let W := fun i : J => v ⁻¹' discWindow i.val.1 (min (5*i.val.2) 1)
  have hw : E ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨a,t,ht,ht1,hx',ha⟩ := he x hx
    obtain ⟨i,hi,hi',hle⟩ := hcover (a,t) ⟨ht,ht1,ha⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,discWindow_expand_inter ht1 (hJ hi).2.1 hle hi' hx'⟩
  have hsum : ∑' i : J, haar1 (B i.val) ≤ haar1 S := by
    have hp : Pairwise (fun i j : J => Disjoint (B i.val) (B j.val)) :=
      fun i j hij => hd i.property j.property (fun e => hij (Subtype.ext e))
    rw [← measure_iUnion hp (fun i => (ho _ (hJ i.property)).measurableSet)]
    exact measure_mono (iUnion_subset fun i => (hJ i.property).2.2)
  refine (measure_mono hw).trans ((measure_iUnion_le _).trans
    (le_trans ?_ (mul_le_mul' (le_refl (C*5)) hsum)))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hi := hJ i.property
  have ht : 0 < i.val.2 := hi.1
  unfold B
  rw [circleArc_mass _ hi.2.1,mul_assoc,← ENNReal.ofReal_ofNat (n := 5),
    ← ENNReal.ofReal_mul (by norm_num)]
  exact (hC _ _ (lt_min (by positivity) zero_lt_one) (min_le_right _ _)).trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (min_le_left _ _)))

end
end PolydiscLean
