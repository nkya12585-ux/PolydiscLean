import PolydiscLean.Submean
import PolydiscLean.BallPolar
import PolydiscLean.MeanMonotone
import PolydiscLean.PolydiscArea
import PolydiscLean.HardyBoundary
import Mathlib.Analysis.Complex.Liouville

open MeasureTheory Metric Real Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem circleAverage_eq_rotMean (F : ℂ → ℝ) (s : ℝ) (_hs : 0 ≤ s)
    (_hF : ContinuousOn F (closedBall 0 s)) :
    circleAverage F 0 s = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) ∂haar1 := by
  unfold circleAverage
  rw [smul_eq_mul]
  have hpi : (2 * π) ≠ 0 := by positivity
  have hsubst : (∫ θ in (0 : ℝ)..(2 * π), F (circleMap 0 s θ)) =
      (2 * π) * ∫ x in (0 : ℝ)..1, F (circleMap 0 s ((2 * π) * x)) := by
    have h := intervalIntegral.integral_comp_mul_left (fun θ => F (circleMap 0 s θ)) hpi
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, mul_one] at h
    rw [h, smul_eq_mul]
    field_simp [hpi]
  rw [hsubst, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have heq_fun : ∀ x : ℝ, F (circleMap 0 s (2 * π * x)) = F ((s : ℂ) * boundaryPoint (x : Circle1)) := by
    intro x
    have hcm : circleMap 0 s (2 * π * x) = (s : ℂ) * boundaryPoint (x : Circle1) := by
      rw [circleMap_zero]
      change (s : ℂ) * Complex.exp ((2 * π * x : ℝ) * Complex.I) =
        (s : ℂ) * fourier (T := (1 : ℝ)) 1 (x : Circle1)
      rw [fourier_apply]
      congr 2
      push_cast
      ring
    rw [hcm]
  have ev : (volume : Measure Circle1) = haar1 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  calc
    ∫ x in (0 : ℝ)..1, F (circleMap 0 s (2 * π * x))
      = ∫ x in (0 : ℝ)..1, F ((s : ℂ) * boundaryPoint (x : Circle1)) :=
          intervalIntegral.integral_congr fun x _ => heq_fun x
    _ = ∫ x in (0 : ℝ)..0 + 1, F ((s : ℂ) * boundaryPoint (x : Circle1)) := by rw [zero_add]
    _ = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) :=
          UnitAddCircle.intervalIntegral_preimage 0 (fun t : Circle1 => F ((s : ℂ) * boundaryPoint t))
    _ = ∫ t : Circle1, F ((s : ℂ) * boundaryPoint t) ∂haar1 := by rw [ev]

theorem local_ball_power_zero {f : ℂ → ℂ} {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    π * R ^ 2 * ‖f 0‖ ^ p ≤ ∫ w in ball 0 R, ‖f w‖ ^ p := by
  let F : ℂ → ℝ := fun w => ‖f w‖ ^ p
  have hF : ContinuousOn F (closedBall 0 R) :=
    hf.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)
  rw [polar_ball_integral F hR hF]
  let J := fun s : ℝ => ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ)
  let A := 2 * π * ‖f 0‖ ^ p
  have h2pi : 0 < 2 * π := by positivity
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 R) : s * A ≤ J s := by
    have hsub : closedBall (0 : ℂ) |s| ⊆ closedBall (0 : ℂ) R := by
      rw [abs_of_pos hs.1]
      exact closedBall_subset_closedBall hs.2.le
    have q := power_submean hs.1 hp (hf.mono hsub)
    have hneg : circleAverage F 0 s = (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, F (circleMap 0 s θ) := by
      rw [circleAverage_eq_integral_add (-π),
        intervalIntegral.integral_comp_add_right (fun θ => F (circleMap 0 s θ))]
      simp only [zero_add, smul_eq_mul]
      rw [show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]
    rw [hneg] at q
    have q' : ‖f 0‖ ^ p ≤ (∫ θ in Ioo (-π) π, F (circleMap 0 s θ)) / (2 * π) := by
      rw [div_eq_inv_mul]; exact q
    have h := (le_div_iff₀ h2pi).mp q'
    unfold J A
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [F, mul_comm, mul_left_comm, mul_assoc] using h)
      hs.1.le
  have cj : Integrable J ((volume : Measure ℝ).restrict (Ioo 0 R)) := by
    let K := Icc (0 : ℝ) R ×ˢ Icc (-π) π
    have cm : Continuous (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) := by
      simp only [circleMap_zero]; fun_prop
    have m : MapsTo (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) K (closedBall 0 R) := by
      intro w hw
      rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hw.1.1]
      exact hw.1.2
    have h := (continuous_fst.continuousOn.mul (hF.comp cm.continuousOn m)).integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod isCompact_Icc)
    have hi := h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  have ci : IntervalIntegrable (fun s : ℝ => s * A) volume 0 R :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have ci' : Integrable (fun s : ℝ => s * A) ((volume : Measure ℝ).restrict (Ioo 0 R)) :=
    ci.1.mono_set Ioo_subset_Ioc_self
  have e := setIntegral_mono_on ci' cj measurableSet_Ioo hpoint
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_mul_const, integral_id] at e
  convert e using 1
  unfold A; ring

theorem local_ball_power {f : ℂ → ℂ} {z : ℂ} {p R R₁ : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hRR : R < R₁) (hf : DifferentiableOn ℂ f (ball z R₁)) :
    π * R ^ 2 * ‖f z‖ ^ p ≤ ∫ w in ball z R, ‖f w‖ ^ p := by
  let g : ℂ → ℂ := fun w => f (z + w)
  have hg_diff : DifferentiableOn ℂ g (ball 0 R₁) := by
    refine hf.comp (differentiable_const z |>.add differentiable_id).differentiableOn ?_
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) :=
    (hg_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hRR)
  have h0 := local_ball_power_zero hp hR hg_an
  have hg0 : g 0 = f z := by simp [g]
  rw [hg0] at h0
  refine h0.trans_eq ?_
  have hmp : MeasurePreserving (fun w : ℂ => z + w) volume volume :=
    measurePreserving_add_left volume z
  have heq : (fun w : ℂ => (ball z R).indicator (fun u => ‖f u‖ ^ p) (z + w)) =
      (ball 0 R).indicator (fun w => ‖g w‖ ^ p) := by
    ext w
    by_cases hw : w ∈ ball (0 : ℂ) R
    · have hw' : z + w ∈ ball z R := by simpa [mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw]
    · have hw' : z + w ∉ ball z R := by simpa [mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw]
  calc
    ∫ w in ball 0 R, ‖g w‖ ^ p
      = ∫ w, (ball 0 R).indicator (fun w => ‖g w‖ ^ p) w := by
          rw [← integral_indicator measurableSet_ball]
    _ = ∫ w, (ball z R).indicator (fun u => ‖f u‖ ^ p) (z + w) := by rw [← heq]
    _ = ∫ u, (ball z R).indicator (fun u => ‖f u‖ ^ p) u := by
          rw [integral_add_left_eq_self]
    _ = ∫ u in ball z R, ‖f u‖ ^ p := by
          rw [integral_indicator measurableSet_ball]

theorem ball_zero_power_le_rotMean {f : ℂ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f unitDisc) (R₀ : Radius) (hR₀ : 0 < R₀.val) :
    ∫ w in ball 0 R₀.val, ‖f w‖ ^ p ≤ π * R₀.val ^ 2 * rotMean f p R₀.val := by
  let F : ℂ → ℝ := fun w => ‖f w‖ ^ p
  have hsub : closedBall (0 : ℂ) R₀.val ⊆ unitDisc := by
    intro w hw
    exact (mem_closedBall_zero_iff.mp hw).trans_lt R₀.property.2
  have hF : ContinuousOn F (closedBall 0 R₀.val) :=
    (hf.continuousOn.mono hsub).norm.rpow_const (fun _ _ => Or.inr hp.le)
  rw [polar_ball_integral F hR₀ hF]
  let J := fun s : ℝ => ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ)
  let B := 2 * π * rotMean f p R₀.val
  have hpoint (s : ℝ) (hs : s ∈ Ioo 0 R₀.val) : J s ≤ s * B := by
    let rs : Radius := ⟨s, ⟨hs.1, hs.2.trans R₀.property.2⟩⟩
    have hsub_s : closedBall (0 : ℂ) s ⊆ closedBall (0 : ℂ) R₀.val :=
      closedBall_subset_closedBall hs.2.le
    have hca : circleAverage F 0 s = rotMean f p s :=
      circleAverage_eq_rotMean F s hs.1.le (hF.mono hsub_s)
    have hneg : circleAverage F 0 s = (2 * π)⁻¹ * ∫ θ in Ioo (-π) π, F (circleMap 0 s θ) := by
      rw [circleAverage_eq_integral_add (-π),
        intervalIntegral.integral_comp_add_right (fun θ => F (circleMap 0 s θ))]
      simp only [zero_add, smul_eq_mul]
      rw [show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]
    have hmono : rotMean f p s ≤ rotMean f p R₀.val :=
      @rot_mono f hf p hp rs R₀ hs.2.le
    have hint : ∫ θ in Ioo (-π) π, F (circleMap 0 s θ) = 2 * π * rotMean f p s := by
      rw [hca] at hneg
      have h2pi : (2 * π) ≠ 0 := by positivity
      calc
        ∫ θ in Ioo (-π) π, F (circleMap 0 s θ)
          = (2 * π) * ((2 * π)⁻¹ * ∫ θ in Ioo (-π) π, F (circleMap 0 s θ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
        _ = 2 * π * rotMean f p s := by rw [← hneg]
    unfold J B
    rw [integral_const_mul, hint]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) hs.1.le
  have cj : Integrable J ((volume : Measure ℝ).restrict (Ioo 0 R₀.val)) := by
    let K := Icc (0 : ℝ) R₀.val ×ˢ Icc (-π) π
    have cm : Continuous (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) := by
      simp only [circleMap_zero]; fun_prop
    have m : MapsTo (fun w : ℝ × ℝ => circleMap 0 w.1 w.2) K (closedBall 0 R₀.val) := by
      intro w hw
      rw [mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_nonneg hw.1.1]
      exact hw.1.2
    have h := (continuous_fst.continuousOn.mul (hF.comp cm.continuousOn m)).integrableOn_compact
      (μ := (volume : Measure ℝ).prod volume) (isCompact_Icc.prod isCompact_Icc)
    have hi := h.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [IntegrableOn, ← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  have ci : IntervalIntegrable (fun s : ℝ => s * B) volume 0 R₀.val :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 R₀.val
  have ci' : Integrable (fun s : ℝ => s * B) ((volume : Measure ℝ).restrict (Ioo 0 R₀.val)) :=
    ci.1.mono_set Ioo_subset_Ioc_self
  have e := setIntegral_mono_on cj ci' measurableSet_Ioo hpoint
  have e2 : (∫ s in Ioo 0 R₀.val, s * B) = π * R₀.val ^ 2 * rotMean f p R₀.val := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR₀.le,
      intervalIntegral.integral_mul_const, integral_id]
    unfold B
    ring
  exact e.trans_eq e2

lemma diff_cons_left {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc (m + 1))) {w' : Fin m → ℂ}
    (hw' : ∀ j, ‖w' j‖ < 1) :
    DifferentiableOn ℂ (fun z => f (Fin.cons z w')) unitDisc := by
  refine hf.comp ?_ ?_
  · exact (differentiable_pi.mpr fun k => Fin.cases differentiable_id
      (fun _ => differentiable_const _) k).differentiableOn
  · intro z hz k
    exact Fin.cases hz (fun j => hw' j) k

lemma diff_cons_right {m : ℕ} {f : (Fin (m + 1) → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc (m + 1))) {z : ℂ} (hz : z ∈ unitDisc) :
    DifferentiableOn ℂ (fun w' : Fin m → ℂ => f (Fin.cons z w')) (polydisc m) := by
  refine hf.comp ?_ ?_
  · exact (differentiable_pi.mpr fun k => Fin.cases (differentiable_const z)
      (fun j => differentiable_apply j) k).differentiableOn
  · intro w' hw' k
    exact Fin.cases hz (fun j => hw' j) k

theorem polydisc_ball_average_le_polyMean :
    ∀ (m : ℕ) {p : ℝ} (_ : 0 < p) (R₀ : Radius) (_ : 0 < R₀.val)
      (f : (Fin m → ℂ) → ℂ) (_ : DifferentiableOn ℂ f (polydisc m))
      (w : Fin m → ℂ) (R : ℝ) (_ : 0 < R)
      (_ : ∀ j, closedBall (w j) R ⊆ ball 0 R₀.val),
      ‖f w‖ ^ p ≤ (R₀.val / R) ^ (2 * m) *
        ∫ u : Torus m, ‖f (ray u R₀.val)‖ ^ p ∂torusMeasure m
  | 0, p, _, R₀, _, f, _, w, R, _, _ => by
    have hw0 : w = 0 := Subsingleton.elim _ _
    have hray : ∀ u : Torus 0, ray u R₀.val = 0 := fun _ => Subsingleton.elim _ _
    simp only [Nat.mul_zero, pow_zero, one_mul, hray, hw0]
    rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  | m + 1, p, hp, R₀, hR₀, f, hf, w, R, hR, hwR => by
    let w' : Fin m → ℂ := Fin.tail w
    have hw'_ball : ∀ j, closedBall (w' j) R ⊆ ball 0 R₀.val := fun j => hwR j.succ
    have hw'_disc : ∀ j, ‖w' j‖ < 1 := fun j => by
      have hm := hw'_ball j (mem_closedBall_self hR.le)
      exact (mem_ball_zero_iff.mp hm).trans R₀.property.2
    have hw0_mem : w 0 ∈ ball (0 : ℂ) R₀.val := hwR 0 (mem_closedBall_self hR.le)
    have hrad_diff : ∃ R₁ : ℝ, R < R₁ ∧ ball (w 0) R₁ ⊆ ball 0 R₀.val := by
      have hdist : ‖w 0‖ + R < R₀.val := by
        by_cases hwz : w 0 = 0
        · rw [hwz, norm_zero, zero_add]
          have hmem : (R : ℂ) ∈ closedBall (w 0) R := by
            rw [hwz, mem_closedBall_zero_iff]
            simp [abs_of_pos hR]
          have hmb := mem_ball_zero_iff.mp (hwR 0 hmem)
          simpa [abs_of_pos hR] using hmb
        · let pt : ℂ := ((‖w 0‖ + R) / ‖w 0‖ : ℝ) * w 0
          have hpt : pt ∈ closedBall (w 0) R := by
            rw [mem_closedBall_iff_norm]
            have heq : pt - w 0 = ((R / ‖w 0‖ : ℝ) : ℂ) * w 0 := by
              dsimp only [pt]
              have hn : ‖w 0‖ ≠ 0 := norm_ne_zero_iff.mpr hwz
              calc
                (((‖w 0‖ + R) / ‖w 0‖ : ℝ) : ℂ) * w 0 - w 0
                  = ((((‖w 0‖ + R) / ‖w 0‖ - 1 : ℝ)) : ℂ) * w 0 := by push_cast; ring
                _ = ((R / ‖w 0‖ : ℝ) : ℂ) * w 0 := by
                    congr 2; field_simp [hn]; ring
            rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hR.le (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hwz)]
          have hm := mem_ball_zero_iff.mp (hwR 0 hpt)
          have hptn : ‖pt‖ = ‖w 0‖ + R := by
            dsimp only [pt]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (by positivity) (norm_nonneg _)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hwz)]
          linarith
      refine ⟨R + (R₀.val - (‖w 0‖ + R)) / 2, ?_, ?_⟩
      · linarith
      · intro z hz
        rw [mem_ball_zero_iff]
        have hdz : ‖z - w 0‖ < R + (R₀.val - (‖w 0‖ + R)) / 2 := by
          simpa [mem_ball, dist_eq_norm] using hz
        calc
          ‖z‖ = ‖w 0 + (z - w 0)‖ := by ring_nf
          _ ≤ ‖w 0‖ + ‖z - w 0‖ := norm_add_le _ _
          _ < ‖w 0‖ + (R + (R₀.val - (‖w 0‖ + R)) / 2) := by linarith
          _ < R₀.val := by linarith
    obtain ⟨R₁, hR₁, hR₁_sub⟩ := hrad_diff
    have h1d : π * R ^ 2 * ‖f w‖ ^ p ≤
        ∫ z in ball (w 0) R, ‖f (Fin.cons z w')‖ ^ p := by
      have hdiff : DifferentiableOn ℂ (fun z => f (Fin.cons z w')) (ball (w 0) R₁) :=
        (diff_cons_left hf hw'_disc).mono fun z hz =>
          (mem_ball_zero_iff.mp (hR₁_sub hz)).trans R₀.property.2
      have hloc := local_ball_power hp hR hR₁ hdiff
      dsimp only [w'] at hloc ⊢
      rwa [Fin.cons_self_tail] at hloc
    have hball_sub : closedBall (w 0) R ⊆ ball (0 : ℂ) R₀.val := hwR 0
    have hF_joint : ContinuousOn
        (fun a : ℂ × Torus m => ‖f (Fin.cons a.1 (ray a.2 R₀.val))‖ ^ p)
        (closedBall (w 0) R ×ˢ univ) := by
      refine ContinuousOn.rpow_const ?_ (fun _ _ => Or.inr hp.le)
      refine ContinuousOn.norm ?_
      refine hf.continuousOn.comp ?_ ?_
      · exact (continuous_pi fun k => Fin.cases continuous_fst
          (fun j => continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp
            ((continuous_apply j).comp continuous_snd))) k).continuousOn
      · intro a ha k
        induction k using Fin.cases with
        | zero => exact (mem_ball_zero_iff.mp (hball_sub ha.1)).trans R₀.property.2
        | succ j =>
          change ‖(R₀.val : ℂ) * boundaryPoint (a.2 j)‖ < 1
          have hb : ‖boundaryPoint (a.2 j)‖ = 1 := Circle.norm_coe _
          rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
          exact R₀.property.2
    have hK_bd : ∃ C : ℝ, ∀ a ∈ closedBall (w 0) R ×ˢ (univ : Set (Torus m)),
        ‖‖f (Fin.cons a.1 (ray a.2 R₀.val))‖ ^ p‖ ≤ C :=
      ((isCompact_closedBall (w 0) R).prod isCompact_univ).exists_bound_of_continuousOn hF_joint
    obtain ⟨C_bd, hC_bd⟩ := hK_bd
    have hmeas_F : AEStronglyMeasurable
        (fun a : ℂ × Torus m => ‖f (Fin.cons a.1 (ray a.2 R₀.val))‖ ^ p)
        ((volume.restrict (ball (w 0) R)).prod (torusMeasure m)) := by
      have h_sub_prod : ball (w 0) R ×ˢ (univ : Set (Torus m)) ⊆ closedBall (w 0) R ×ˢ univ :=
        prod_mono ball_subset_closedBall Subset.rfl
      have hm := (hF_joint.mono h_sub_prod).aestronglyMeasurable
        (μ := (volume : Measure ℂ).prod (torusMeasure m))
        (measurableSet_ball.prod MeasurableSet.univ)
      rw [← Measure.restrict_univ (μ := torusMeasure m), Measure.prod_restrict]
      exact hm
    have h_int_prod : Integrable
        (fun a : ℂ × Torus m => ‖f (Fin.cons a.1 (ray a.2 R₀.val))‖ ^ p)
        ((volume.restrict (ball (w 0) R)).prod (torusMeasure m)) := by
      have h_fin : IsFiniteMeasure (volume.restrict (ball (w 0) R)) :=
        MeasureTheory.isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      refine (integrable_const C_bd).mono' hmeas_F ?_
      rw [← Measure.restrict_univ (μ := torusMeasure m), Measure.prod_restrict,
        ae_restrict_iff' (measurableSet_ball.prod MeasurableSet.univ)]
      refine ae_of_all _ fun q hq => ?_
      exact hC_bd q ⟨ball_subset_closedBall hq.1, hq.2⟩
    have h_ih : ∫ z in ball (w 0) R, ‖f (Fin.cons z w')‖ ^ p ≤
        (R₀.val / R) ^ (2 * m) * ∫ u' : Torus m,
          (∫ z in ball (w 0) R, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p) ∂torusMeasure m := by
      have h_lhs_int : IntegrableOn (fun z => ‖f (Fin.cons z w')‖ ^ p) (ball (w 0) R) := by
        have hc1 : ContinuousOn (fun z => ‖f (Fin.cons z w')‖ ^ p) (closedBall (w 0) R) := by
          refine ((diff_cons_left hf hw'_disc).continuousOn.mono fun z hz =>
            (mem_ball_zero_iff.mp (hball_sub hz)).trans R₀.property.2).norm.rpow_const
            (fun _ _ => Or.inr hp.le)
        exact (hc1.integrableOn_compact (isCompact_closedBall (w 0) R)).mono_set
          ball_subset_closedBall
      have h_rhs_int : IntegrableOn
          (fun z => (R₀.val / R) ^ (2 * m) *
            ∫ u' : Torus m, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p ∂torusMeasure m)
          (ball (w 0) R) :=
        h_int_prod.integral_prod_left.const_mul _
      calc
        ∫ z in ball (w 0) R, ‖f (Fin.cons z w')‖ ^ p
          ≤ ∫ z in ball (w 0) R, (R₀.val / R) ^ (2 * m) *
              ∫ u' : Torus m, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p ∂torusMeasure m := by
            refine setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_ball fun z hz => ?_
            have hz_disc : z ∈ unitDisc := (mem_ball_zero_iff.mp (hball_sub (ball_subset_closedBall hz))).trans R₀.property.2
            exact polydisc_ball_average_le_polyMean m hp R₀ hR₀
              (fun x => f (Fin.cons z x)) (diff_cons_right hf hz_disc) w' R hR hw'_ball
        _ = (R₀.val / R) ^ (2 * m) * ∫ z in ball (w 0) R,
              (∫ u' : Torus m, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p ∂torusMeasure m) := by
            rw [integral_const_mul]
        _ = (R₀.val / R) ^ (2 * m) * ∫ u' : Torus m,
              (∫ z in ball (w 0) R, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p) ∂torusMeasure m := by
            rw [integral_integral_swap h_int_prod]
    have h_outer : ∫ u' : Torus m,
          (∫ z in ball (w 0) R, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p) ∂torusMeasure m ≤
        π * R₀.val ^ 2 * ∫ u : Torus (m + 1), ‖f (ray u R₀.val)‖ ^ p ∂torusMeasure (m + 1) := by
      have h_slice_le (u' : Torus m) :
          (∫ z in ball (w 0) R, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p) ≤
            π * R₀.val ^ 2 * rotMean (fun z => f (Fin.cons z (ray u' R₀.val))) p R₀.val := by
        have hray_disc : ∀ j, ‖ray u' R₀.val j‖ < 1 := fun j => by
          change ‖(R₀.val : ℂ) * boundaryPoint (u' j)‖ < 1
          have hb : ‖boundaryPoint (u' j)‖ = 1 := Circle.norm_coe _
          rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
          exact R₀.property.2
        have hdiff_u : DifferentiableOn ℂ (fun z => f (Fin.cons z (ray u' R₀.val))) unitDisc :=
          diff_cons_left hf hray_disc
        have h_int_big : IntegrableOn (fun z => ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p)
            (ball 0 R₀.val) := by
          have hc0 : ContinuousOn (fun z => ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p)
              (closedBall 0 R₀.val) :=
            (hdiff_u.continuousOn.mono fun z hz =>
              (mem_closedBall_zero_iff.mp hz).trans_lt R₀.property.2).norm.rpow_const
              (fun _ _ => Or.inr hp.le)
          exact (hc0.integrableOn_compact (isCompact_closedBall (0 : ℂ) R₀.val)).mono_set
            ball_subset_closedBall
        have hsub_open : ball (w 0) R ⊆ ball (0 : ℂ) R₀.val :=
          ball_subset_closedBall.trans hball_sub
        have hm_le := setIntegral_mono_set h_int_big
          (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) p)
          (show ball (w 0) R ≤ᵐ[volume] ball (0 : ℂ) R₀.val from ae_of_all _ fun z hz => hsub_open hz)
        exact hm_le.trans (ball_zero_power_le_rotMean hp hdiff_u R₀ hR₀)
      have hcont_tot : Continuous (fun q : Torus m × Circle1 =>
          ‖f (Fin.cons ((R₀.val : ℂ) * boundaryPoint q.2) (ray q.1 R₀.val))‖ ^ p) := by
        refine Continuous.rpow_const (Continuous.norm ?_) (fun _ => Or.inr hp.le)
        refine hf.continuousOn.comp_continuous ?_ fun a k => by
          induction k using Fin.cases with
          | zero =>
            change ‖(R₀.val : ℂ) * boundaryPoint a.2‖ < 1
            have hb : ‖boundaryPoint a.2‖ = 1 := Circle.norm_coe _
            rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
            exact R₀.property.2
          | succ j =>
            change ‖(R₀.val : ℂ) * boundaryPoint (a.1 j)‖ < 1
            have hb : ‖boundaryPoint (a.1 j)‖ = 1 := Circle.norm_coe _
            rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀]
            exact R₀.property.2
        exact continuous_pi fun k => Fin.cases
          (continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp continuous_snd))
          (fun j => continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp
            ((continuous_apply j).comp continuous_fst))) k
      have hint_tot : Integrable
          (fun q : Torus m × Circle1 =>
            ‖f (Fin.cons ((R₀.val : ℂ) * boundaryPoint q.2) (ray q.1 R₀.val))‖ ^ p)
          ((torusMeasure m).prod haar1) :=
        hcont_tot.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h_int_rot : Integrable (fun u' : Torus m =>
          π * R₀.val ^ 2 * rotMean (fun z => f (Fin.cons z (ray u' R₀.val))) p R₀.val)
          (torusMeasure m) :=
        hint_tot.integral_prod_left.const_mul (π * R₀.val ^ 2)
      calc
        ∫ u' : Torus m, (∫ z in ball (w 0) R, ‖f (Fin.cons z (ray u' R₀.val))‖ ^ p) ∂torusMeasure m
          ≤ ∫ u' : Torus m, π * R₀.val ^ 2 *
              rotMean (fun z => f (Fin.cons z (ray u' R₀.val))) p R₀.val ∂torusMeasure m := by
            exact integral_mono h_int_prod.integral_prod_right h_int_rot h_slice_le
        _ = π * R₀.val ^ 2 * ∫ u' : Torus m,
              (∫ θ : Circle1,
                ‖f (Fin.cons ((R₀.val : ℂ) * boundaryPoint θ) (ray u' R₀.val))‖ ^ p ∂haar1)
              ∂torusMeasure m := by
            rw [integral_const_mul]; rfl
        _ = π * R₀.val ^ 2 * ∫ u : Torus (m + 1), ‖f (ray u R₀.val)‖ ^ p ∂torusMeasure (m + 1) := by
            congr 1
            let e : Torus (m + 1) ≃ᵐ Torus m × Circle1 :=
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Circle1) 0).trans
                (MeasurableEquiv.prodComm (α := Circle1) (β := Torus m))
            have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => haar1) 0
            have hswap : MeasurePreserving
                (MeasurableEquiv.prodComm (α := Circle1) (β := Torus m))
                (haar1.prod (torusMeasure m)) ((torusMeasure m).prod haar1) :=
              Measure.measurePreserving_swap
            have hcomp : MeasurePreserving e (torusMeasure (m + 1)) ((torusMeasure m).prod haar1) :=
              hswap.comp hmp
            rw [← integral_prod _ hint_tot,
              ← hcomp.integral_comp e.measurableEmbedding
                (fun q : Torus m × Circle1 =>
                  ‖f (Fin.cons ((R₀.val : ℂ) * boundaryPoint q.2) (ray q.1 R₀.val))‖ ^ p)]
            apply integral_congr_ae (ae_of_all _ fun u => ?_)
            have h2 : (e u).2 = u 0 := rfl
            have h1 : (e u).1 = Fin.tail u := rfl
            rw [h1, h2]
            exact congrArg (fun x => ‖f x‖ ^ p) (funext fun k => Fin.cases rfl (fun j => rfl) k)
    have hcomb := h1d.trans (h_ih.trans (mul_le_mul_of_nonneg_left h_outer (by positivity)))
    have hpiR : 0 < π * R ^ 2 := by positivity
    calc
      ‖f w‖ ^ p
        = (π * R ^ 2)⁻¹ * (π * R ^ 2 * ‖f w‖ ^ p) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpiR.ne', one_mul]
      _ ≤ (π * R ^ 2)⁻¹ * ((R₀.val / R) ^ (2 * m) *
            (π * R₀.val ^ 2 * ∫ u : Torus (m + 1), ‖f (ray u R₀.val)‖ ^ p ∂torusMeasure (m + 1))) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (R₀.val / R) ^ (2 * (m + 1)) *
            ∫ u : Torus (m + 1), ‖f (ray u R₀.val)‖ ^ p ∂torusMeasure (m + 1) := by
          rw [mul_add, mul_one, pow_add, pow_two]
          field_simp [hpiR.ne', Real.pi_ne_zero, hR.ne']

theorem polydisc_point_eval {m : ℕ} {p ρ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc m))
    {w : Fin m → ℂ} (hw : ∀ j, ‖w j‖ ≤ ρ) :
    ‖f w‖ₑ ^ p ≤ ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * m)) * polyHardy p f := by
  let R : ℝ := (1 - ρ) / 4
  have hR : 0 < R := by unfold R; linarith
  let R₀val : ℝ := (3 + ρ) / 4
  have hR₀pos : 0 < R₀val := by unfold R₀val; linarith
  have hR₀lt : R₀val < 1 := by unfold R₀val; linarith
  let R₀ : Radius := ⟨R₀val, hR₀pos, hR₀lt⟩
  have hwR : ∀ j, closedBall (w j) R ⊆ ball 0 R₀.val := by
    intro j z hz
    rw [mem_ball_zero_iff]
    have hdz : ‖z - w j‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖w j + (z - w j)‖ := by ring_nf
      _ ≤ ‖w j‖ + ‖z - w j‖ := norm_add_le _ _
      _ ≤ ρ + R := add_le_add (hw j) hdz
      _ < R₀.val := by change ρ + (1 - ρ) / 4 < (3 + ρ) / 4; linarith
  have hreal := polydisc_ball_average_le_polyMean m hp R₀ hR₀pos f hf w R hR hwR
  have hratio : R₀.val / R = (3 + ρ) / (1 - ρ) := by
    change ((3 + ρ) / 4) / ((1 - ρ) / 4) = (3 + ρ) / (1 - ρ)
    field_simp
  rw [hratio] at hreal
  have he := ENNReal.ofReal_le_ofReal hreal
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm,
    ENNReal.ofReal_mul (by positivity)] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hcont : Continuous (fun u : Torus m => ‖f (ray u R₀.val)‖ ^ p) := by
    refine Continuous.rpow_const (Continuous.norm ?_) (fun _ => Or.inr hp.le)
    refine hf.continuousOn.comp_continuous ?_ fun u j => ?_
    · exact continuous_pi fun j => continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp
        (continuous_apply j))
    · change ‖(R₀.val : ℂ) * boundaryPoint (u j)‖ < 1
      have hb : ‖boundaryPoint (u j)‖ = 1 := Circle.norm_coe _
      rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀pos]
      exact hR₀lt
  rw [← power_integral_conversion (torusMeasure m) (fun u => f (ray u R₀.val)) hp hcont]
  exact le_iSup (fun r : Radius => ∫⁻ u : Torus m, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) R₀

theorem polydisc_dilation_sub_bound {m : ℕ} {p ρ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : (Fin m → ℂ) → ℂ), DifferentiableOn ℂ f (polydisc m) → polyHardy p f ≠ ∞ →
        ∀ (w : Fin m → ℂ), (∀ j, ‖w j‖ ≤ ρ) →
          ∀ (r : ℝ), 1 - (1 - ρ) / 4 ≤ r → r ≤ 1 →
            ‖f w - f ((r : ℂ) • w)‖ ≤ C * (1 - r) * (polyHardy p f).toReal ^ (1 / p) := by
  let ρ' : ℝ := (1 + ρ) / 2
  have hρ'0 : 0 ≤ ρ' := by unfold ρ'; linarith
  have hρ'1 : ρ' < 1 := by unfold ρ'; linarith
  let K_eval : ℝ := ((3 + ρ') / (1 - ρ')) ^ (2 * m)
  have hK_eval : 0 ≤ K_eval := by unfold K_eval; positivity
  let C : ℝ := (4 / (1 - ρ)) * K_eval ^ (1 / p)
  refine ⟨C, by unfold C; positivity, fun f hf hfin w hw r hr1 hr2 => ?_⟩
  let δ : ℝ := (1 - ρ) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  let g : ℂ → ℂ := fun ζ => f (ζ • w)
  have hball_maps : MapsTo (fun ζ : ℂ => ζ • w) (closedBall (1 : ℂ) δ)
      {z : Fin m → ℂ | ∀ j, ‖z j‖ ≤ ρ'} := by
    intro ζ hζ j
    have hn : ‖ζ‖ ≤ 1 + δ := by
      have hd : ‖ζ - 1‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hζ
      calc
        ‖ζ‖ = ‖(1 : ℂ) + (ζ - 1)‖ := by ring_nf
        _ ≤ ‖(1 : ℂ)‖ + ‖ζ - 1‖ := norm_add_le _ _
        _ ≤ 1 + δ := add_le_add (by simp : ‖(1 : ℂ)‖ ≤ 1) hd
    change ‖ζ * w j‖ ≤ ρ'
    rw [norm_mul]
    calc
      ‖ζ‖ * ‖w j‖ ≤ (1 + δ) * ρ := mul_le_mul hn (hw j) (norm_nonneg _) (by positivity)
      _ = ρ + ρ * ((1 - ρ) / 2) := by dsimp only [δ]; ring
      _ ≤ ρ + 1 * ((1 - ρ) / 2) := by gcongr
      _ = ρ' := by dsimp only [ρ']; ring
  have hg_diff : DifferentiableOn ℂ g (ball (1 : ℂ) δ) := by
    refine hf.comp ?_ ?_
    · exact (differentiable_pi.mpr fun j => differentiable_id.mul (differentiable_const (w j))).differentiableOn
    · intro ζ hζ j
      exact (hball_maps (ball_subset_closedBall hζ) j).trans_lt hρ'1
  let M : ℝ := (K_eval * (polyHardy p f).toReal) ^ (1 / p)
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_bd : ∀ ζ ∈ closedBall (1 : ℂ) δ, ‖g ζ‖ ≤ M := by
    intro ζ hζ
    have hev := polydisc_point_eval hp hρ'0 hρ'1 hf (hball_maps hζ)
    have hpow : ‖g ζ‖ ^ p ≤ K_eval * (polyHardy p f).toReal := by
      have hev_top : ENNReal.ofReal (‖g ζ‖ ^ p) ≤
          ENNReal.ofReal (K_eval * (polyHardy p f).toReal) := by
        simpa [g, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm,
          ENNReal.ofReal_mul hK_eval, ENNReal.ofReal_toReal hfin] using hev
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK_eval ENNReal.toReal_nonneg)).mp hev_top
    calc
      ‖g ζ‖ = (‖g ζ‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (K_eval * (polyHardy p f).toReal) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (by positivity)
  have hderiv_bd : ∀ t ∈ closedBall (1 : ℂ) (δ / 2), ‖deriv g t‖ ≤ M / (δ / 2) := by
    intro t ht
    have hsub : closedBall t (δ / 2) ⊆ closedBall (1 : ℂ) δ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz ht ⊢
      calc
        ‖z - 1‖ = ‖(z - t) + (t - 1)‖ := by ring_nf
        _ ≤ ‖z - t‖ + ‖t - 1‖ := norm_add_le _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hz ht
        _ = δ := add_halves δ
    have hsub_open : ball t (δ / 2) ⊆ ball (1 : ℂ) δ := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have ht' : ‖t - 1‖ ≤ δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using ht
      calc
        ‖z - 1‖ = ‖(z - t) + (t - 1)‖ := by ring_nf
        _ ≤ ‖z - t‖ + ‖t - 1‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hz ht'
        _ = δ := add_halves δ
    have hdc : DiffContOnCl ℂ g (ball t (δ / 2)) := by
      refine ⟨hg_diff.mono hsub_open, ?_⟩
      rw [closure_ball t (half_pos hδ).ne']
      refine hf.continuousOn.comp
        ((differentiable_pi.mpr fun j : Fin m =>
          differentiable_id.mul (differentiable_const (w j))) :
            Differentiable ℂ (fun ζ : ℂ => ζ • w)).continuous.continuousOn
        (fun ζ hζ j => (hball_maps (hsub hζ) j).trans_lt hρ'1)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ) hdc
      fun z hz => hM_bd z (hsub (sphere_subset_closedBall hz))
  have hseg : ∀ t ∈ Set.Icc r 1, ((t : ℂ)) ∈ closedBall (1 : ℂ) (δ / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    dsimp only [δ]; linarith [ht.1]
  have h_real_diff : ∀ t ∈ Set.Icc r 1,
      HasDerivWithinAt (fun x : ℝ => g (x : ℂ)) (deriv g (t : ℂ)) (Set.Icc r 1) t := by
    intro t ht
    have hgt_diff : DifferentiableAt ℂ g (t : ℂ) := by
      have ht_ball : (t : ℂ) ∈ ball (1 : ℂ) δ := by
        have hm := hseg t ht
        rw [mem_closedBall] at hm
        exact hm.trans_lt (half_lt_self hδ)
      exact hg_diff.differentiableAt (isOpen_ball.mem_nhds ht_ball)
    have h_comp := hgt_diff.hasDerivAt.comp_ofReal
    exact h_comp.hasDerivWithinAt
  have h_mvt := norm_image_sub_le_of_norm_deriv_le_segment' (E := ℂ) h_real_diff
    (fun t ht => hderiv_bd _ (hseg t (Ico_subset_Icc_self ht))) 1 (by simp [hr2])
  have h_mvt' : ‖g 1 - g r‖ ≤ (M / (δ / 2)) * (1 - r) := by
    simpa [hr2] using h_mvt
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  calc
    ‖f w - f ((r : ℂ) • w)‖ = ‖g 1 - g r‖ := by simp [g]
    _ ≤ (M / (δ / 2)) * (1 - r) := h_mvt'
    _ = C * (1 - r) * (polyHardy p f).toReal ^ (1 / p) := by
        dsimp only [M, C, δ]
        rw [Real.mul_rpow hK_eval ENNReal.toReal_nonneg]
        field_simp [h1ρ]
        ring

end
end PolydiscLean