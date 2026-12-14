import PolydiscLean.DiscVitali
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def discShadow (G : ℂ → ℂ) (u : Circle1) : ℝ≥0∞ :=
  ‖G (boundaryPoint u)‖ₑ ^ 2 +
    ⨆ z : unitDisc, ⨆ (_ : u ∈ circleArc (discAngle z.val) (1-‖z.val‖)), ‖G z.val‖ₑ ^ 2

theorem discShadow_measurable {G : ℂ → ℂ} (hg : Continuous G) :
    Measurable (discShadow G) := by
  unfold discShadow
  refine (((hg.comp continuous_boundaryPoint).measurable.eNorm).pow_const 2).add ?_
  apply LowerSemicontinuous.measurable
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  change y < ⨆ z : unitDisc, ⨆ (_ : u ∈ circleArc (discAngle z.val) (1-‖z.val‖)), ‖G z.val‖ₑ ^ 2 at hu
  obtain ⟨z,hz⟩ := lt_iSup_iff.mp hu
  obtain ⟨ha,he⟩ := lt_iSup_iff.mp hz
  have ho : IsOpen (circleArc (discAngle z.val) (1-‖z.val‖)) := by
    rw [circleArc_ball _ (sub_le_self _ (norm_nonneg _))]
    exact isOpen_ball
  refine mem_of_superset (ho.mem_nhds ha) ?_
  intro v hv
  change y < ⨆ z : unitDisc, ⨆ (_ : v ∈ circleArc (discAngle z.val) (1-‖z.val‖)), ‖G z.val‖ₑ ^ 2
  exact lt_iSup_iff.mpr ⟨z,lt_iSup_iff.mpr ⟨hv,he⟩⟩

theorem discShadow_witness {G : ℂ → ℂ} (hg : Continuous G)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {y : ℝ} (hy : 0 < y) (he : ENNReal.ofReal y ≤ ‖G z‖ₑ ^ 2) :
    ∃ a t : ℝ, 0 < t ∧ t ≤ 1 ∧ z ∈ discWindow a t ∧
      circleArc a t ⊆ {u | ENNReal.ofReal y ≤ 2 * discShadow G u} := by
  let a := discAngle z
  have hw (t : ℝ) (ht : t ≤ 1) (hd : 1-‖z‖ ≤ t) : z ∈ discWindow a t := by
    rw [mem_discWindow_iff ht hz]
    change (a : Circle1) ∈ expandedArc a t 1 ∧ 1-‖z‖ ≤ min (1*t) 1
    rw [expandedArc_ball a ht,one_mul,min_eq_left ht]
    exact ⟨mem_closedBall_self (by linarith),hd⟩
  rcases hz.lt_or_eq with h|h
  · have ht1 := sub_le_self (1:ℝ) (norm_nonneg z)
    refine ⟨a,_,sub_pos.mpr h,ht1,hw _ ht1 le_rfl,fun u hu => ?_⟩
    have hh : ‖G z‖ₑ ^ 2 ≤ discShadow G u :=
      by
        unfold discShadow
        refine le_trans ?_ le_add_self
        refine le_iSup_of_le (⟨z,h⟩ : unitDisc) ?_
        exact le_iSup (fun _ : u ∈ circleArc a (1-‖z‖) => ‖G z‖ₑ ^ 2) hu
    exact (he.trans hh).trans (by rw [two_mul]; exact le_self_add)
  · have ha : boundaryPoint (a:Circle1) = z := by
      simpa only [h,Complex.ofReal_one,one_mul,a] using disc_polar_reconstruction z
    have hc : Continuous (fun u => 2 * ‖G (boundaryPoint u)‖ₑ ^ 2) :=
      (ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞) ≠ ∞)).comp
        ((ENNReal.continuous_rpow_const (y := 2)).comp (hg.comp continuous_boundaryPoint).eNorm |>.congr (fun _ => ENNReal.rpow_two _))
    have hh : ENNReal.ofReal y < 2 * ‖G (boundaryPoint (a:Circle1))‖ₑ ^ 2 := by
      rw [ha]
      refine lt_of_lt_of_le ?_ (mul_le_mul' (le_refl (2:ℝ≥0∞)) he)
      rw [two_mul]
      exact ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hy).ne'
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (Ioi_mem_nhds hh))
    let t := min δ 1
    have ht := lt_min hδ zero_lt_one
    have ht1 : t ≤ 1 := min_le_right _ _
    refine ⟨a,t,ht,ht1,hw _ ht1 (by rw [h]; linarith),?_⟩
    rw [circleArc_ball _ ht1]
    intro u hu
    have hu' := hball (ball_subset_ball (show t/2 ≤ δ from
      (half_lt_self ht).le.trans (min_le_left _ _)) hu)
    change ENNReal.ofReal y < 2 * ‖G (boundaryPoint u)‖ₑ ^ 2 at hu'
    change ENNReal.ofReal y ≤ 2 * discShadow G u
    exact hu'.le.trans (mul_le_mul' le_rfl le_self_add)

theorem discShadow_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → ℂ) (hv : Measurable v) (hs : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1)
    {C : ℝ≥0∞} (hc : C ≠ ∞) (hC : ∀ a t : ℝ, 0 < t → t ≤ 1 →
      μ (v ⁻¹' discWindow a t) ≤ C * ENNReal.ofReal t)
    {G : ℂ → ℂ} (hg : Continuous G) :
    (∫⁻ x, ‖G (v x)‖ₑ ^ 2 ∂μ) ≤ C*5 * (2 * ∫⁻ u, discShadow G u ∂haar1) := by
  have h1 : Measurable (fun x => ‖G (v x)‖ₑ ^ 2) :=
    (hg.measurable.comp hv).eNorm.pow_const _
  have h2 : Measurable (fun u => 2 * discShadow G u) :=
    measurable_const.mul (discShadow_measurable hg)
  rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
    lintegral_eq_lintegral_measure_ofReal_le μ h1.aemeasurable,
    lintegral_eq_lintegral_measure_ofReal_le haar1 h2.aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness : C*5 ≠ ∞)]
  refine setLIntegral_mono' measurableSet_Ioi ?_
  intro y hy
  let E := {x | ENNReal.ofReal y ≤ ‖G (v x)‖ₑ ^ 2 ∧ ‖v x‖ ≤ 1}
  refine le_trans (b := μ E) (measure_mono_ae ?_) ?_
  · filter_upwards [hs] with x hx
    exact fun h => ⟨h,hx⟩
  exact disc_window_cover_measure μ v hC _ E fun x hx =>
    discShadow_witness hg hx.2 hy hx.1

end
end PolydiscLean
