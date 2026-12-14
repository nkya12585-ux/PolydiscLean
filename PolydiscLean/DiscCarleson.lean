import PolydiscLean.DiscShadow
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def PeakMeanControl (G : ℂ → ℂ) : Prop :=
  ∀ z ∈ unitDisc, ‖G z‖ₑ ≤ ENNReal.ofReal (64 / (1-‖z‖)) *
      ∫⁻ u, ‖windowPeak (1-‖z‖) (boundaryPoint (discAngle z : Circle1)) (boundaryPoint u) 2‖ₑ *
        ‖G (boundaryPoint u)‖ₑ ∂haar1

theorem discShadow_estimate :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ G : ℂ → ℂ, Continuous G → PeakMeanControl G →
      (∫⁻ u, discShadow G u ∂haar1) ≤ K * ∫⁻ u, ‖G (boundaryPoint u)‖ₑ ^ 2 ∂haar1 := by
  obtain ⟨C,hC,H⟩ := periodic_maximal_bound (a := 2) (b := 2) one_lt_two one_lt_two
  let D : ℝ≥0∞ := 64 * (2 * ∑' k, kernelWeight k)
  have hD : D ≠ ∞ := by have := kernelWeight_finite; unfold D; finiteness
  let K := 1 + D^2*C
  have hk : K ≠ ∞ := by unfold K; finiteness
  refine ⟨K+1,by finiteness,?_⟩
  intro G hg hp
  let f := fun u => G (boundaryPoint u)
  have hf : Measurable f := (hg.comp continuous_boundaryPoint).measurable
  let A := ∫⁻ u, ‖f u‖ₑ ^ 2 ∂haar1
  by_cases ha : A = ∞
  · change _ ≤ (K+1) * A
    rw [ha, ENNReal.mul_top (by positivity)]
    exact le_top
  have hm : (∫⁻ x in Ioc (0:ℝ) 1, centeredMax (cutLift f) x ^ 2 ∂volume) ≤ C * A := by
    have HH := H 1 (fun _ => f) (fun _ => hf)
    norm_num [Fin.sum_univ_one,ENNReal.rpow_two] at HH
    exact HH (lt_top_iff_ne_top.mpr ha)
  let M := fun x => centeredMax (cutLift f) x
  have hb (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) (z : unitDisc)
      (h : (x:Circle1) ∈ circleArc (discAngle z.val) (1-‖z.val‖)) :
      ‖G z.val‖ₑ ≤ D * M x := by
    let t := 1-‖z.val‖
    have ht : 0 < t := sub_pos.mpr z.property
    have ht1 : t ≤ 1 := sub_le_self _ (norm_nonneg _)
    rw [circleArc_ball _ ht1,mem_ball] at h
    refine (hp z.val z.property).trans ((mul_le_mul' le_rfl
      (peak_boundary_maximal f hf _ ht ht1 hx h.le)).trans_eq ?_)
    have he : ENNReal.ofReal (64/t) * ENNReal.ofReal t = 64 := by
      rw [← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ ht.ne']
      norm_num
    change ENNReal.ofReal (64/t) * _ = 64 * (2 * ∑' k, kernelWeight k) * M x
    conv_rhs => rw [← he]
    unfold M
    ac_rfl

  have hl := lift_one_period (discShadow G) (discShadow_measurable hg) 0
  rw [zero_add] at hl
  have hA := lift_one_period (fun u => ‖f u‖ₑ ^ 2) (hf.eNorm.pow_const 2) 0
  rw [zero_add] at hA
  rw [← hl]
  have hmf : Measurable (fun x : ℝ => ‖f (x:Circle1)‖ₑ ^ 2) :=
    (hf.comp AddCircle.measurable_mk').eNorm.pow_const _
  refine le_trans (b := ∫⁻ x in Ioc (0:ℝ) 1, ‖f (x:Circle1)‖ₑ ^ 2 +
    D^2 * M x ^ 2 ∂volume) ?_ ?_
  · apply setLIntegral_mono' measurableSet_Ioc
    intro x hx
    unfold discShadow
    refine add_le_add le_rfl (iSup_le fun z => iSup_le fun hz => ?_)
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le (hb x hx z hz) 2
  · rw [lintegral_add_left hmf, hA, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hD)]
    refine (add_le_add (le_refl A) (mul_le_mul' le_rfl hm)).trans ?_
    change _ ≤ (K+1)*A
    refine le_trans ?_ (mul_le_mul' (show K ≤ K+1 from le_self_add) le_rfl)
    unfold K
    rw [add_mul,one_mul,mul_assoc]

theorem disc_carleson_peak :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (v : X → ℂ), Measurable v → (∀ᵐ x ∂μ, ‖v x‖ ≤ 1) →
      ∀ C : ℝ≥0∞, C ≠ ∞ → (∀ a t : ℝ, 0 < t → t ≤ 1 →
        μ (v ⁻¹' discWindow a t) ≤ C * ENNReal.ofReal t) →
      ∀ G : ℂ → ℂ, Continuous G → PeakMeanControl G →
      (∫⁻ x, ‖G (v x)‖ₑ ^ 2 ∂μ) ≤ K * C * ∫⁻ u, ‖G (boundaryPoint u)‖ₑ ^ 2 ∂haar1 := by
  obtain ⟨K,hK,H⟩ := discShadow_estimate
  refine ⟨5*2*K,by finiteness,?_⟩
  intro X _ μ v hv hs C hc hC G hg hp
  exact (discShadow_integral μ v hv hs hc hC hg).trans
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl (H G hg hp))).trans_eq (by ac_rfl))

end
end PolydiscLean

