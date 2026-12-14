import PolydiscLean.PointEval
import PolydiscLean.BoundaryPullback

open MeasureTheory Metric Real Set
open scoped ENNReal Topology

namespace PolydiscLean

theorem polar_annulus_integral (F : ℂ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hF : ContinuousOn F (closedBall 0 b)) :
    (∫ w in {w : ℂ | ‖w‖ ∈ Ioo a b}, F w) =
      ∫ s in Ioo a b, ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ) := by
  let S : Set ℂ := {w | ‖w‖ ∈ Ioo a b}
  have hS : MeasurableSet S := measurableSet_Ioo.preimage continuous_norm.measurable
  have e (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
    simp
  have h := Complex.integral_comp_polarCoord_symm (S.indicator F)
  rw [integral_indicator hS] at h
  change (∫ w in S, F w) = _
  rw [← h]
  simp_rw [e, smul_eq_mul]
  let U : Set (ℝ × ℝ) := (fun p => circleMap 0 p.1 p.2) ⁻¹' S
  have move (p : ℝ × ℝ) :
      p.1 * S.indicator F (circleMap 0 p.1 p.2) = U.indicator (fun p => p.1 * F (circleMap 0 p.1 p.2)) p := by
    by_cases hp : circleMap 0 p.1 p.2 ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ U from hp)]
    · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ U from hp), mul_zero]
  simp_rw [move]
  let T := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  have hc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    simp only [circleMap_zero]
    fun_prop
  have hU : MeasurableSet U := hc.measurable hS
  have he : U ∩ T = Ioo a b ×ˢ Ioo (-π) π := by
    ext p
    simp only [U, S, T, mem_inter_iff, mem_preimage, mem_ofPred_eq, norm_circleMap_zero,
      mem_prod, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨hp, hp0, hθ⟩
      exact ⟨by simpa only [abs_of_pos hp0] using hp, hθ⟩
    · rintro ⟨hp, hθ⟩
      have hp0 := ha.trans_lt hp.1
      exact ⟨by simpa only [abs_of_pos hp0] using hp, hp0, hθ⟩
  change (∫ p in T, U.indicator (fun p => p.1 * F (circleMap 0 p.1 p.2)) p) = _
  rw [integral_indicator hU, Measure.restrict_restrict hU, he]
  change (∫ p in Ioo a b ×ˢ Ioo (-π) π, p.1 * F (circleMap 0 p.1 p.2) ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.prod_restrict]
  apply integral_prod
  rw [Measure.prod_restrict]
  let K := Icc a b ×ˢ Icc (-π) π
  have hmaps : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) K (closedBall 0 b) := by
    intro p hp
    rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg (ha.trans hp.1.1)]
    exact hp.1.2
  have hcont := continuous_fst.continuousOn.mul (hF.comp hc.continuousOn hmaps)
  exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem disc_evaluation_power_le_rotMean {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f unitDisc) (R : Radius) {z : ℂ} (hz : ‖z‖ < R.val) :
    ‖f z‖ ^ p ≤ (8 / (R.val - ‖z‖)) * rotMean f p R.val := by
  let δ := (R.val - ‖z‖) / 2
  let a := max 0 (‖z‖ - δ)
  let b := ‖z‖ + δ
  let F : ℂ → ℝ := fun z => ‖f z‖ ^ p
  let S : Set ℂ := {w | ‖w‖ ∈ Ioo a b}
  have hδ : 0 < δ := half_pos (sub_pos.mpr hz)
  have ha : 0 ≤ a := le_max_left _ _
  have hab : a < b := max_lt (by dsimp [b]; positivity) (by dsimp [b]; linarith)
  have hb : b < R.val := by dsimp [b, δ]; linarith
  have hF : ContinuousOn F (closedBall 0 R.val) :=
    (hf.continuousOn.mono fun _ hw => (mem_closedBall_zero_iff.mp hw).trans_lt R.property.2).norm.rpow_const
      (fun _ _ => Or.inr hp.le)
  have hFint : IntegrableOn F (closedBall 0 R.val) :=
    hF.integrableOn_compact (isCompact_closedBall _ _)
  have hST : S ⊆ closedBall 0 R.val := fun _ hw =>
    mem_closedBall_zero_iff.mpr (hw.2.le.trans hb.le)
  have hsub : ball z δ ≤ᵐ[volume] S := by
    have hae : ∀ᵐ w : ℂ ∂volume, w ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with w hw0 hw
    have hdist : ‖w - z‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hw
    have hdist' : ‖z - w‖ < δ := by rwa [norm_sub_rev]
    exact ⟨max_lt (norm_pos_iff.mpr hw0) (by linarith [norm_sub_norm_le z w]),
      by dsimp [b]; linarith [norm_sub_norm_le w z]⟩
  have h₁ : π * δ ^ 2 * ‖f z‖ ^ p ≤ ∫ w in S, F w := by
    have hdsub : ball z (3 * δ / 2) ⊆ unitDisc := by
      intro w hw
      have hdist : ‖w - z‖ < 3 * δ / 2 := by simpa only [mem_ball, dist_eq_norm] using hw
      have hB := R.property.2
      change ‖w‖ < 1
      dsimp [δ] at hdist
      linarith [norm_sub_norm_le w z]
    exact (local_ball_power hp hδ (by linarith) (hf.mono hdsub)).trans
      (setIntegral_mono_set (hFint.mono_set hST) (ae_of_all _ (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) hsub)
  let J : ℝ → ℝ := fun s => ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ)
  have hJint : IntegrableOn J (Ioo a b) := by
    let K := Icc a b ×ˢ Icc (-π) π
    have cm : Continuous (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) := by
      simp only [circleMap_zero]
      fun_prop
    have hc : MapsTo (fun q : ℝ × ℝ => circleMap 0 q.1 q.2) K (closedBall 0 R.val) := by
      intro q hq
      rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg (ha.trans hq.1.1)]
      exact hq.1.2.trans hb.le
    have h := (continuous_fst.continuousOn.mul (hF.comp cm.continuousOn hc)).integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod isCompact_Icc)
    have hi := h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  let B := 2 * π * rotMean f p R.val
  have hB : 0 ≤ B := by
    unfold B rotMean
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hJ (s : ℝ) (hs : s ∈ Ioo a b) : J s ≤ B := by
    have hs0 := ha.trans_lt hs.1
    have hs1 := hs.2.trans (hb.trans R.property.2)
    let rs : Radius := ⟨s, hs0, hs1⟩
    have hsa : circleAverage F 0 s = rotMean f p s :=
      circleAverage_eq_rotMean F s hs0.le (hF.mono (closedBall_subset_closedBall (hs.2.trans hb).le))
    have hi : circleAverage F 0 s = (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, F (circleMap 0 s θ) := by
      rw [circleAverage_eq_integral_add (-π),
        intervalIntegral.integral_comp_add_right (fun θ => F (circleMap 0 s θ))]
      simp only [zero_add, smul_eq_mul]
      rw [show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]
    have hi' : (∫ θ in Ioo (-π) π, F (circleMap 0 s θ)) = (2 * π) * rotMean f p s := by
      rw [hsa] at hi
      calc
        _ = (2 * π) * ((2 * π)⁻¹ * ∫ θ in Ioo (-π) π, F (circleMap 0 s θ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]
        _ = _ := by rw [← hi]
    have hmono := @rot_mono f hf p hp rs R (hs.2.trans hb).le
    have hsle : s ≤ 1 := hs1.le
    unfold J
    rw [integral_const_mul, hi']
    calc
      _ ≤ s * B := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) hs0.le
      _ ≤ B := mul_le_of_le_one_left hB hsle
  have h₂ : (∫ w in S, F w) ≤ (b - a) * B := by
    change (∫ w in {w : ℂ | ‖w‖ ∈ Ioo a b}, F w) ≤ _
    rw [polar_annulus_integral F ha (hF.mono (closedBall_subset_closedBall hb.le))]
    have hi := setIntegral_mono_on hJint (integrable_const B) measurableSet_Ioo hJ
    have hc : (∫ _s in Ioo a b, B) = (b - a) * B := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_const, smul_eq_mul]
    exact hi.trans_eq hc
  have hba : b - a ≤ 2 * δ := by dsimp [b]; linarith [le_max_right 0 (‖z‖ - δ)]
  have h₃ := h₁.trans (h₂.trans (mul_le_mul_of_nonneg_right hba hB))
  have hpos : 0 < π * δ ^ 2 := by positivity
  calc
    ‖f z‖ ^ p ≤ (2 * δ * B) / (π * δ ^ 2) := (le_div_iff₀ hpos).mpr (by simpa only [mul_comm (‖f z‖ ^ p)] using h₃)
    _ = (8 / (R.val - ‖z‖)) * rotMean f p R.val := by
      have hd : 2 * δ = R.val - ‖z‖ := by dsimp [δ]; ring
      dsimp [B]
      rw [← hd]
      field_simp [Real.pi_ne_zero, hδ.ne']
      ring

theorem disc_evaluation_enorm_le_radial {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f unitDisc) (R : Radius) {z : ℂ} (hz : ‖z‖ < R.val) :
    ‖f z‖ₑ ^ p ≤ ENNReal.ofReal (8 / (R.val - ‖z‖)) *
      ∫⁻ u, ‖f ((R.val : ℂ) * boundaryPoint u)‖ₑ ^ p ∂haar1 := by
  have hcont : Continuous (fun u : Circle1 => f ((R.val : ℂ) * boundaryPoint u)) := by
    apply hf.continuousOn.comp_continuous
      (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)
    intro u
    change ‖(R.val : ℂ) * boundaryPoint u‖ < 1
    rw [norm_mul, (show ‖boundaryPoint u‖ = 1 from Circle.norm_coe _), mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos R.property.1]
    exact R.property.2
  have he := power_integral_conversion haar1
    (fun u => f ((R.val : ℂ) * boundaryPoint u)) hp
      (hcont.norm.rpow_const (fun _ => Or.inr hp.le))
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    he, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (disc_evaluation_power_le_rotMean hp hf R hz)

set_option maxHeartbeats 650000 in
theorem polydisc_evaluation_enorm_le_radial :
    ∀ (m : ℕ) {p : ℝ}, 0 < p → (R : Radius) →
      ∀ {f : (Fin m → ℂ) → ℂ}, DifferentiableOn ℂ f (polydisc m) →
        ∀ {w : Fin m → ℂ}, (∀ j, ‖w j‖ < R.val) →
          ‖f w‖ₑ ^ p ≤ (∏ j, ENNReal.ofReal (8 / (R.val - ‖w j‖))) *
            ∫⁻ u, ‖f (ray u R.val)‖ₑ ^ p ∂torusMeasure m := by
  intro m
  induction m with
  | zero =>
    intro p hp R f hf w hw
    have he (u : Torus 0) : ray u R.val = w := Subsingleton.elim _ _
    simp [he]
  | succ m ih =>
    intro p hp R f hf w hw
    let w₁ := w 0
    let w' := Fin.tail w
    let C₁ : ℝ≥0∞ := ENNReal.ofReal (8 / (R.val - ‖w₁‖))
    let C' : ℝ≥0∞ := ∏ j, ENNReal.ofReal (8 / (R.val - ‖w' j‖))
    let g := fun z : ℂ => f (Fin.cons z w')
    let H := fun (u' : Torus m) (u₁ : Circle1) =>
      ‖f (Fin.cons ((R.val : ℂ) * boundaryPoint u₁) (ray u' R.val))‖ₑ ^ p
    have hgd : DifferentiableOn ℂ g unitDisc :=
      diff_cons_left hf (fun j => (hw j.succ).trans R.property.2)
    have hbound₁ := disc_evaluation_enorm_le_radial hp hgd R (hw 0)
    have hbound₂ (u₁ : Circle1) : ‖g ((R.val : ℂ) * boundaryPoint u₁)‖ₑ ^ p ≤
        C' * ∫⁻ u' : Torus m, H u' u₁ ∂torusMeasure m := by
      have hz : (R.val : ℂ) * boundaryPoint u₁ ∈ unitDisc := by
        change ‖(R.val : ℂ) * boundaryPoint u₁‖ < 1
        rw [norm_mul, (show ‖boundaryPoint u₁‖ = 1 from Circle.norm_coe _), mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos R.property.1]
        exact R.property.2
      exact ih hp R (diff_cons_right hf hz) (fun j => hw j.succ)
    have htail : C' ≠ ∞ := by
      dsimp [C']
      exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
    let e : Torus (m + 1) ≃ᵐ Circle1 × Torus m :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Circle1) 0
    have hmp : MeasurePreserving e (torusMeasure (m + 1)) (haar1.prod (torusMeasure m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => haar1) 0
    have hcont : Continuous (fun q : Circle1 × Torus m =>
        f (Fin.cons ((R.val : ℂ) * boundaryPoint q.1) (ray q.2 R.val))) := by
      apply hf.continuousOn.comp_continuous
      · exact continuous_pi fun j => Fin.cases
          (continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp continuous_fst))
          (fun k => continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp
            ((continuous_apply k).comp continuous_snd))) j
      · intro q j
        have heq : Fin.cons ((R.val : ℂ) * boundaryPoint q.1) (ray q.2 R.val) =
            ray (e.symm q) R.val := by
          funext j
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · rfl
        rw [heq]
        exact ray_radius_mem _ R j
    have hmH : Measurable (fun q : Circle1 × Torus m => H q.2 q.1) := hcont.measurable.eNorm.pow_const _
    have hprod : (∫⁻ u₁, ∫⁻ u', H u' u₁ ∂torusMeasure m ∂haar1) =
        ∫⁻ u, ‖f (ray u R.val)‖ₑ ^ p ∂torusMeasure (m + 1) := by
      rw [← lintegral_prod _ hmH.aemeasurable, ← hmp.map_eq, lintegral_map hmH e.measurable]
      apply lintegral_congr
      intro u
      change ‖f (Fin.cons ((R.val : ℂ) * boundaryPoint (u 0)) (ray (Fin.tail u) R.val))‖ₑ ^ p = _
      have heq : Fin.cons ((R.val : ℂ) * boundaryPoint (u 0)) (ray (Fin.tail u) R.val) =
          ray u R.val := by
        funext j
        exact Fin.cases rfl (fun k => rfl) j
      rw [heq]
    calc
      ‖f w‖ₑ ^ p ≤ C₁ * ∫⁻ u, ‖g ((R.val : ℂ) * boundaryPoint u)‖ₑ ^ p ∂haar1 := by
        have he : Fin.cons (w 0) w' = w := Fin.cons_self_tail w
        simpa only [g, C₁, w₁, he] using hbound₁
      _ ≤ C₁ * ∫⁻ u₁, C' * ∫⁻ u', H u' u₁ ∂torusMeasure m ∂haar1 :=
        mul_le_mul' le_rfl (lintegral_mono hbound₂)
      _ = _ := by
        rw [lintegral_const_mul' _ _ htail, hprod, ← mul_assoc, Fin.prod_univ_succ]
        rfl

theorem polydisc_point_eval_sharp {m : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc m))
    {w : Fin m → ℂ} (hw : w ∈ polydisc m) :
    ‖f w‖ₑ ^ p ≤ (∏ j, ENNReal.ofReal (16 / (1 - ‖w j‖))) * polyHardy p f := by
  have hlt : ‖w‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr hw
  have hnorm := norm_nonneg w
  let R : Radius := ⟨(1 + ‖w‖) / 2, by constructor <;> linarith⟩
  have hRw (j : Fin m) : ‖w j‖ < R.val := by
    have hj := norm_le_pi_norm w j
    dsimp [R]
    linarith
  have hrad := polydisc_evaluation_enorm_le_radial m hp R hf hRw
  have hmean : (∫⁻ u, ‖f (ray u R.val)‖ₑ ^ p ∂torusMeasure m) ≤ polyHardy p f :=
    le_iSup (fun r : Radius => ∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) R
  refine hrad.trans (mul_le_mul' ?_ hmean)
  refine Finset.prod_le_prod' fun j _ => ENNReal.ofReal_le_ofReal ?_
  have h₁ : (1 - ‖w j‖) / 2 ≤ R.val - ‖w j‖ := by
    have hj := norm_le_pi_norm w j
    dsimp [R]
    linarith
  have h₂ : 0 < (1 - ‖w j‖) / 2 := half_pos (sub_pos.mpr (hw j))
  calc
    8 / (R.val - ‖w j‖) ≤ 8 / ((1 - ‖w j‖) / 2) := div_le_div_of_nonneg_left (by norm_num) h₂ h₁
    _ = 16 / (1 - ‖w j‖) := by
      field_simp [(sub_pos.mpr (hw j)).ne']
      norm_num


end PolydiscLean
