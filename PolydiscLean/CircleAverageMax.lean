import PolydiscLean.DiscPairLocal
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem angle_distance (x a : ℝ) (h : |x-a| ≤ 1/2) :
    dist (x : Circle1) (a : Circle1) = |x-a| := by
  rw [dist_eq_norm,← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num : (1 : ℝ) ≠ 0)).mpr
    (by simpa using h)

theorem expandedArc_ball (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    expandedArc a t 1 = closedBall (a : Circle1) (t/2) := by
  simp only [expandedArc,one_mul,min_eq_left ht]
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h : |x-a| ≤ t/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [mem_closedBall,angle_distance x a (by linarith)]
  · intro hu
    obtain ⟨x,_,rfl⟩ := (show u ∈ ((↑) : ℝ → Circle1) '' Ioc 0 (0+1) by
      rw [AddCircle.coe_image_Ioc_eq]; trivial)
    obtain ⟨n,hn⟩ := nearest_lift x a
    rw [mem_closedBall,← circle_shift x n,angle_distance _ _ hn,abs_le] at hu
    exact ⟨x+n,⟨by linarith [hu.1],by linarith [hu.2]⟩,circle_shift x n⟩

theorem circleArc_ball (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    circleArc a t = ball (a : Circle1) (t/2) := by
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h : |x-a| < t/2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rwa [mem_ball,angle_distance x a (by linarith)]
  · intro hu
    obtain ⟨x,_,rfl⟩ := (show u ∈ ((↑) : ℝ → Circle1) '' Ioc 0 (0+1) by
      rw [AddCircle.coe_image_Ioc_eq]; trivial)
    obtain ⟨n,hn⟩ := nearest_lift x a
    rw [mem_ball,← circle_shift x n,angle_distance _ _ hn,abs_lt] at hu
    exact ⟨x+n,⟨by linarith [hu.1],by linarith [hu.2]⟩,circle_shift x n⟩

theorem circleArc_mass (a : ℝ) {t : ℝ} (ht : t ≤ 1) :
    haar1 (circleArc a t) = ENNReal.ofReal t := by
  have he : expandedArc a t 1 =ᵐ[haar1] circleArc a t := by
    have hn (b : ℝ) : ∀ᵐ x ∂haar1, x ≠ (b : Circle1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hn (a-t/2),hn (a+t/2)] with x hl hr

    refine ⟨fun hx => ?_,fun h => circleArc_subset_expandedArc a t ht h⟩
    simp only [expandedArc, one_mul, min_eq_left ht] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y, ⟨hy.1.lt_of_ne (fun e => hl (by rw [e])),
      hy.2.lt_of_ne (fun e => hr (by rw [e]))⟩, rfl⟩
  have hhaar : (volume : Measure Circle1) = haar1 := by
    simpa only [ENNReal.ofReal_one, one_smul] using
      (AddCircle.volume_eq_smul_haarAddCircle : (volume : Measure Circle1) = ENNReal.ofReal 1 • haar1)
  rw [← measure_congr he,expandedArc_ball a ht,← hhaar,AddCircle.volume_closedBall,
    show 2 * (t / 2) = t by ring, min_eq_right ht]

theorem circle_average_maximal (f : Circle1 → ℂ) (hf : Measurable f)
    (a : ℝ) {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1)
    (hx' : dist (x : Circle1) (a : Circle1) ≤ t/2) :
    (∫⁻ u in expandedArc a t 1, ‖f u‖ₑ ∂haar1) ≤
      ENNReal.ofReal (4*t) * centeredMax (cutLift f) x := by
  obtain ⟨n,hn⟩ := nearest_lift a x
  let b := a+(n:ℝ)
  have hb : (b : Circle1) = (a : Circle1) := circle_shift _ _
  have hxb : |b-x| ≤ t/2 := by
    rw [← angle_distance b x hn,hb,dist_comm]
    exact hx'
  let F := (expandedArc a t 1).indicator (fun u => ‖f u‖ₑ)
  have hF : Measurable F := hf.eNorm.indicator (measurable_expandedArc _ _ _)
  rw [← lintegral_indicator (measurable_expandedArc _ _ _),
    ← lift_one_period F hF (b-1/2)]
  have hi : (∫⁻ y in Ioc (b-1/2) (b-1/2+1), F (y:Circle1) ∂volume) ≤
      ∫⁻ y in Ioo (x-2*t) (x+2*t), ‖cutLift f y‖ₑ ∂volume := by
    rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioo]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Ioc (b-1/2) (b-1/2+1)
    · rw [indicator_of_mem hy]
      unfold F
      by_cases hz : (y:Circle1) ∈ expandedArc a t 1
      · rw [indicator_of_mem hz]
        rw [expandedArc_ball a ht1,mem_closedBall,← hb,angle_distance y b
          (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩),abs_le] at hz
        obtain ⟨h₁,h₂⟩ := abs_le.mp hxb
        have hy' : y ∈ Ioo (x-2*t) (x+2*t) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
        have hy'' : y ∈ Ioc (-1:ℝ) 2 := ⟨by linarith [hz.1,hx.1],by linarith [hz.2,hx.2]⟩
        rw [indicator_of_mem hy',cutLift,indicator_of_mem hy'']
      · rw [indicator_of_notMem hz]; exact zero_le
    · rw [indicator_of_notMem hy]; exact zero_le
  refine hi.trans ?_
  have h := interval_centered_bound (f := cutLift f) (x := x) (r := 2*t)
    (by positivity) le_rfl le_rfl
  rw [show 2*(2*t) = 4*t by ring] at h
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal (4*t))) h)
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]

end
end PolydiscLean

