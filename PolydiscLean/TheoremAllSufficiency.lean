import PolydiscLean.TheoremAllCompactNecessity
import PolydiscLean.HpComplete
import PolydiscLean.InputAreaBound
import PolydiscLean.PolydiscWindowPeaks
import PolydiscLean.CellEnergySum
import PolydiscLean.EuclideanMesh
import PolydiscLean.PolynomialCellCoordinates
import PolydiscLean.MvPolySlice
import PolydiscLean.PolydiscArea
import PolydiscLean.PointEval
import PolydiscLean.WindowTail
import PolydiscLean.RadialTrace
import PolydiscLean.BoundaryPeaks
import PolydiscLean.Submean
import PolydiscLean.BallSubmean

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace PolydiscLean

noncomputable section

lemma norm_boundaryPoint (t : Circle1) : ‖boundaryPoint t‖ = 1 := Circle.norm_coe _

lemma continuous_boundaryPoint : Continuous boundaryPoint := (fourier (1 : ℤ)).continuous

lemma mvPoly_eval_continuous {d : ℕ} (F : MvPolynomial (Fin d) ℂ) :
    Continuous (fun w : Fin d → ℂ => MvPolynomial.eval w F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (continuous_apply i)

lemma mvPoly_eval_differentiable {d : ℕ} (F : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun w : Fin d → ℂ => MvPolynomial.eval w F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.eval_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]
    exact hp.mul (differentiable_apply i)

lemma mul_boundaryPoint_discAngle (z : ℂ) :
    (‖z‖ : ℂ) * boundaryPoint (discAngle z : Circle1) = z := by
  by_cases hz : z = 0
  · subst hz
    simp
  · have hbp : boundaryPoint (discAngle z : Circle1) = Complex.exp (↑z.arg * Complex.I) := by
      unfold boundaryPoint discAngle
      rw [fourier_coe_apply]
      congr 1
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi]
    rw [hbp]
    exact Complex.norm_mul_exp_arg_mul_I z

lemma isOpen_polydisc (m : ℕ) : IsOpen (polydisc m) := by
  have h : polydisc m = Set.pi Set.univ (fun _ : Fin m => Metric.ball (0 : ℂ) 1) := by
    ext z
    simp [polydisc]
  rw [h]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => Metric.isOpen_ball)

lemma eval_zero_le_polyHardy {m : ℕ} {p : ℝ} (hp : 0 ≤ p) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (polydisc m)) :
    ‖f 0‖ₑ ^ p ≤ polyHardy p f := by
  have h0_mem : (0 : Fin m → ℂ) ∈ polydisc m := fun j => by simp
  have hf0 : ContinuousAt (fun z => ‖f z‖ ^ p) 0 :=
    ((hf.continuousOn.continuousAt ((isOpen_polydisc m).mem_nhds h0_mem)).norm).rpow_const (Or.inr hp)
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (‖f 0‖ ^ p - (n + 1 : ℝ)⁻¹))
      Filter.atTop (nhds (‖f 0‖ₑ ^ p)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f 0)) hp]
    refine ENNReal.continuous_ofReal.tendsto _ |>.comp ?_
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  have hpos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hball : ∀ᶠ z : Fin m → ℂ in nhds 0, ‖f 0‖ ^ p - (n + 1 : ℝ)⁻¹ ≤ ‖f z‖ ^ p := by
    filter_upwards [hf0.eventually (Metric.ball_mem_nhds (‖f 0‖ ^ p) hpos)] with z hz
    rw [Real.dist_eq, abs_sub_lt_iff] at hz
    linarith
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hball
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let rR : Radius := ⟨r, hr_mem⟩
  have hray_norm : ∀ u : Torus m, dist (ray u r) 0 < δ := by
    intro u
    rw [dist_pi_lt_iff hδ]
    intro j
    have hnorm : dist (ray u r j) ((0 : Fin m → ℂ) j) = r := by
      simp [ray, norm_boundaryPoint, abs_of_pos hr_mem.1]
    rw [hnorm]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hpt : ∀ u : Torus m, ENNReal.ofReal (‖f 0‖ ^ p - (n + 1 : ℝ)⁻¹) ≤ ‖f (ray u rR.1)‖ₑ ^ p := by
    intro u
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f (ray u rR.1))) hp]
    exact ENNReal.ofReal_le_ofReal (hδ_ball (hray_norm u))
  have hprob : torusMeasure m Set.univ = 1 := by
    have : IsProbabilityMeasure (torusMeasure m) := by
      unfold torusMeasure
      infer_instance
    exact measure_univ
  calc
    ENNReal.ofReal (‖f 0‖ ^ p - (n + 1 : ℝ)⁻¹)
      = ∫⁻ _ : Torus m, ENNReal.ofReal (‖f 0‖ ^ p - (n + 1 : ℝ)⁻¹) ∂torusMeasure m := by
          simp [hprob]
    _ ≤ ∫⁻ u : Torus m, ‖f (ray u rR.1)‖ₑ ^ p ∂torusMeasure m :=
          lintegral_mono hpt
    _ ≤ polyHardy p f := by
          unfold polyHardy
          exact le_iSup (fun s : Radius => ∫⁻ u : Torus m, ‖f (ray u s.1)‖ₑ ^ p ∂torusMeasure m) rR

private lemma periodic_circleAverage_integral_eq {g : ℂ → ℂ} {u : ℂ} {s : ℝ} :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2 =
      (2 * Real.pi * s) * Real.circleAverage (fun w => ‖g w‖ ^ 2) u s := by
  have hper : Function.Periodic (fun θ => ‖g (u + circleMap 0 s θ)‖ ^ 2) (2 * Real.pi) := by
    intro θ
    have hc : circleMap 0 s (θ + 2 * Real.pi) = circleMap 0 s θ := by
      simp [circleMap, add_mul, Complex.exp_add]
    exact congrArg (fun z => ‖g (u + z)‖ ^ 2) hc
  have hint1 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2 =
      s * ∫ θ in (-Real.pi)..Real.pi, ‖g (u + circleMap 0 s θ)‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact MeasureTheory.integral_Ioc_eq_integral_Ioo.symm
  have hpeq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : (-Real.pi : ℝ) + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [h1, h2] at hpeq
  have hca : Real.circleAverage (fun w => ‖g w‖ ^ 2) u s =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (u + circleMap 0 s θ)‖ ^ 2 := by
    simp [Real.circleAverage, circleMap, add_comm u]
  rw [hint1, hpeq, hca]
  field_simp [Real.pi_ne_zero]

lemma lintegral_ball_areaMeasure_submean {g : ℂ → ℂ} {u : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall u δ)) :
    ‖g u‖ ^ 2 ≤ (δ ^ 2)⁻¹ * ∫ w in Metric.ball u δ, ‖g w‖ ^ 2 ∂areaMeasure := by
  have hg_cont : ContinuousOn g (Metric.closedBall u δ) := hg.continuousOn
  have hcont : ContinuousOn (fun w => ‖g (u + w)‖ ^ 2) (Metric.closedBall 0 δ) := by
    have hcomp : ContinuousOn (fun w => g (u + w)) (Metric.closedBall 0 δ) := by
      refine hg_cont.comp (continuous_const.add continuous_id).continuousOn ?_
      intro w hw
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    exact (continuous_norm.comp_continuousOn hcomp).pow 2
  have hsub : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      ‖g u‖ ^ 2 ≤ Real.circleAverage (fun w => ‖g w‖ ^ 2) u s := by
    intro s hs
    have hs_le : |s| ≤ δ := by
      rw [abs_of_pos hs.1]
      exact hs.2.le
    have hp := power_submean (f := g) (z := u) (r := s) (p := 2) hs.1 (by norm_num)
      (hg.mono (Metric.closedBall_subset_closedBall hs_le))
    simpa only [Real.rpow_two] using hp
  have hpol : ∫ w in Metric.ball 0 δ, ‖g (u + w)‖ ^ 2 =
      ∫ s in Set.Ioo (0 : ℝ) δ,
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2 :=
    polar_ball_integral (fun w => ‖g (u + w)‖ ^ 2) hδ hcont
  have hshift : ∫ w in Metric.ball u δ, ‖g w‖ ^ 2 = ∫ w in Metric.ball 0 δ, ‖g (u + w)‖ ^ 2 := by
    rw [← MeasureTheory.integral_indicator measurableSet_ball,
      ← MeasureTheory.integral_indicator measurableSet_ball,
      ← MeasureTheory.integral_add_left_eq_self (fun w => (Metric.ball u δ).indicator (fun z => ‖g z‖ ^ 2) w) u]
    congr 1
    ext w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) δ
    · have hw' : u + w ∈ Metric.ball u δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      simp [hw, hw']
    · have hw' : u + w ∉ Metric.ball u δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      simp [hw, hw']
  have harea : ∫ w in Metric.ball u δ, ‖g w‖ ^ 2 ∂areaMeasure =
      (Real.pi)⁻¹ * ∫ w in Metric.ball u δ, ‖g w‖ ^ 2 := by
    simp [areaMeasure, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [harea, hshift, hpol]
  have hint_s : ∫ s in Set.Ioo (0 : ℝ) δ,
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2 =
      ∫ s in Set.Ioo (0 : ℝ) δ, (2 * Real.pi * s) * Real.circleAverage (fun w => ‖g w‖ ^ 2) u s :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => periodic_circleAverage_integral_eq)
  rw [hint_s]
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) δ).bddAbove_image hcont
  let M : ℝ := max M₀ 0
  have hM : ∀ w ∈ Metric.closedBall (0 : ℂ) δ, ‖g (u + w)‖ ^ 2 ≤ M :=
    fun w hw => le_trans (hM₀ ⟨w, hw, rfl⟩) (le_max_left _ _)
  have h_aesm : AEStronglyMeasurable
      (fun s : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2)
      (volume.restrict (Set.Ioo 0 δ)) := by
    have harg_cont : Continuous (fun q : ℝ × ℝ => u + circleMap 0 q.1 q.2) := by
      have hc : (fun q : ℝ × ℝ => u + circleMap 0 q.1 q.2) =
          fun q => u + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
        ext q
        simp [circleMap]
      rw [hc]
      exact continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))
    have hmem_fn : ∀ q ∈ Set.Ioo (0 : ℝ) δ ×ˢ Set.Ioo (-Real.pi) Real.pi,
        u + circleMap 0 q.1 q.2 ∈ Metric.closedBall u δ := by
      intro q hq
      rw [Metric.mem_closedBall, dist_self_add_left, norm_circleMap_zero, abs_of_pos hq.1.1]
      exact hq.1.2.le
    have hg_comp : ContinuousOn (fun q : ℝ × ℝ => g (u + circleMap 0 q.1 q.2))
        (Set.Ioo 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      hg_cont.comp harg_cont.continuousOn hmem_fn
    have hcm : ContinuousOn (fun q : ℝ × ℝ => q.1 * ‖g (u + circleMap 0 q.1 q.2)‖ ^ 2)
        (Set.Ioo 0 δ ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
      continuous_fst.continuousOn.mul ((continuous_norm.comp_continuousOn hg_comp).pow 2)
    have hsm : AEStronglyMeasurable (fun q : ℝ × ℝ => q.1 * ‖g (u + circleMap 0 q.1 q.2)‖ ^ 2)
        ((volume.restrict (Set.Ioo 0 δ)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact hcm.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
    exact hsm.integral_prod_right'
  have hpol_int : IntegrableOn
      (fun s : ℝ => ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2)
      (Set.Ioo 0 δ) := by
    have hconst : Integrable (fun _ : ℝ => δ * (2 * Real.pi * M)) (volume.restrict (Set.Ioo 0 δ)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' h_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hnonneg : 0 ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2 :=
      integral_nonneg (fun θ => mul_nonneg hs.1.le (sq_nonneg _))
    rw [Real.norm_of_nonneg hnonneg]
    calc
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * ‖g (u + circleMap 0 s θ)‖ ^ 2
        ≤ ∫ _ in Set.Ioo (-Real.pi) Real.pi, δ * M := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo ?_
          · have hcs1 : ContinuousOn (fun θ : ℝ => g (u + circleMap 0 s θ))
                (Set.Icc (-Real.pi) Real.pi) := by
              refine hg_cont.comp (continuous_const.add (continuous_circleMap 0 s)).continuousOn ?_
              intro θ _
              rw [Metric.mem_closedBall, dist_self_add_left, norm_circleMap_zero, abs_of_pos hs.1]
              exact hs.2.le
            have hcs : ContinuousOn (fun θ : ℝ => s * ‖g (u + circleMap 0 s θ)‖ ^ 2)
                (Set.Icc (-Real.pi) Real.pi) :=
              continuousOn_const.mul ((continuous_norm.comp_continuousOn hcs1).pow 2)
            exact hcs.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
          · intro θ _
            have hmem : circleMap 0 s θ ∈ Metric.closedBall (0 : ℂ) δ := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hs.1]
              exact hs.2.le
            exact mul_le_mul hs.2.le (hM _ hmem) (sq_nonneg _) hδ.le
      _ = δ * (2 * Real.pi * M) := by
          simp [Real.volume_Ioo]
          rw [max_eq_left (by positivity)]
          ring
  have hlow : ∫ s in Set.Ioo (0 : ℝ) δ, (2 * Real.pi * s) * ‖g u‖ ^ 2 ≤
      ∫ s in Set.Ioo (0 : ℝ) δ, (2 * Real.pi * s) * Real.circleAverage (fun w => ‖g w‖ ^ 2) u s := by
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo ?_
    · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    · exact hpol_int.congr_fun (fun s _ => periodic_circleAverage_integral_eq) measurableSet_Ioo
    · intro s hs
      exact mul_le_mul_of_nonneg_left (hsub s hs) (mul_nonneg (by positivity) hs.1.le)
  have hval : ∫ s in Set.Ioo (0 : ℝ) δ, (2 * Real.pi * s) * ‖g u‖ ^ 2 =
      Real.pi * δ ^ 2 * ‖g u‖ ^ 2 := by
    have : ∫ s in Set.Ioo (0 : ℝ) δ, (2 * Real.pi * s) * ‖g u‖ ^ 2 =
        (2 * Real.pi * ‖g u‖ ^ 2) * ∫ s in (0 : ℝ)..δ, s := by
      rw [intervalIntegral.integral_of_le hδ.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun s _ => by ring)
    rw [this, integral_id]
    ring
  calc
    ‖g u‖ ^ 2 = (δ ^ 2)⁻¹ * ((Real.pi)⁻¹ * (Real.pi * δ ^ 2 * ‖g u‖ ^ 2)) := by
      field_simp [hδ.ne', Real.pi_ne_zero]
    _ ≤ (δ ^ 2)⁻¹ * ((Real.pi)⁻¹ * ∫ s in Set.Ioo (0 : ℝ) δ,
        (2 * Real.pi * s) * Real.circleAverage (fun w => ‖g w‖ ^ 2) u s) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le))
        (inv_nonneg.mpr (sq_nonneg δ))
      simpa only [hval] using hlow

lemma hardyPower_eq_boundary_of_continuousOn {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g unitDisc) (hc : ContinuousOn g (Metric.closedBall 0 1)) :
    hardyPower p g = ∫⁻ t : Circle1, ‖g (boundaryPoint t)‖ₑ ^ p ∂haar1 := by
  let G : (Fin 1 → ℂ) → ℂ := fun z => g (z 0)
  have hGd : DifferentiableOn ℂ G (polydisc 1) :=
    hg.comp (differentiable_apply 0).differentiableOn (fun _ hz => hz 0)
  have hGc : ContinuousOn G (closedPolydisc 1) :=
    hc.comp (continuous_apply 0).continuousOn (fun _ hz => by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz 0)
  have hclosed := hardy_closed_boundary hGd hGc hp
  have hmp2 : MeasurePreserving (fun u : Torus 1 => u 0) (torusMeasure 1) haar1 := by
    simpa [torusMeasure] using MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => haar1) 0
  have hm_bd : Measurable (fun t : Circle1 => ‖g (boundaryPoint t)‖ₑ ^ p) :=
    ((hc.comp_continuous continuous_boundaryPoint (fun t => by
      simp [Metric.mem_closedBall, dist_eq_norm, norm_boundaryPoint])).measurable.eNorm).pow_const p
  have heq : ∫⁻ u : Torus 1, ‖G (ray u 1)‖ₑ ^ p ∂torusMeasure 1 =
      ∫⁻ t : Circle1, ‖g (boundaryPoint t)‖ₑ ^ p ∂haar1 := by
    simpa [G, ray] using hmp2.lintegral_comp hm_bd
  have hle : hardyPower p g ≤ polyHardy p G := by
    unfold hardyPower
    refine iSup_le ?_
    intro r
    have hm_r : Measurable (fun t : Circle1 => ‖g ((r.1 : ℂ) * boundaryPoint t)‖ₑ ^ p) :=
      ((hc.comp_continuous (continuous_const.mul continuous_boundaryPoint) (fun t => by
        rw [Metric.mem_closedBall, dist_zero_right, Pi.mul_apply, norm_mul, norm_boundaryPoint, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.2.1]
        exact r.2.2.le)).measurable.eNorm).pow_const p
    calc
      ∫⁻ t : Circle1, ‖g ((r.1 : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1
        = ∫⁻ u : Torus 1, ‖G (ray u r.1)‖ₑ ^ p ∂torusMeasure 1 := by
          simpa [G, ray] using (hmp2.lintegral_comp hm_r).symm
      _ ≤ polyHardy p G := by
          unfold polyHardy
          exact le_iSup (fun s : Radius =>
            ∫⁻ u : Torus 1, ‖G (ray u s.1)‖ₑ ^ p ∂torusMeasure 1) r
  have hge : ∫⁻ t : Circle1, ‖g (boundaryPoint t)‖ₑ ^ p ∂haar1 ≤ hardyPower p g := by
    let rseq : ℕ → ℝ := fun n => 1 - (n + 2 : ℝ)⁻¹
    have hrseq_mem : ∀ n : ℕ, rseq n ∈ Set.Ioo (0 : ℝ) 1 := by
      intro n
      have hn : (1 : ℝ) < n + 2 := by
        have : (2 : ℕ) ≤ n + 2 := Nat.le_add_left 2 n
        exact_mod_cast (by omega : 1 < n + 2)
      exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hn), sub_lt_self 1 (inv_pos.mpr (by linarith))⟩
    have htend : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rseq] using tendsto_const_nhds.sub hinv
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image (continuous_norm.comp_continuousOn hc)
    let M : ℝ≥0∞ := ENNReal.ofReal ((max M₀ 0) ^ p)
    have hbound : ∀ n : ℕ, ∀ t : Circle1, ‖g ((rseq n : ℂ) * boundaryPoint t)‖ₑ ^ p ≤ M := by
      intro n t
      have hmem : (rseq n : ℂ) * boundaryPoint t ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_boundaryPoint, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrseq_mem n).1]
        exact (hrseq_mem n).2.le
      have hleM : ‖g ((rseq n : ℂ) * boundaryPoint t)‖ ≤ max M₀ 0 :=
        le_trans (hM₀ ⟨_, hmem, rfl⟩) (le_max_left _ _)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hleM hp.le)
    have hlim : Filter.Tendsto
        (fun n => ∫⁻ t : Circle1, ‖g ((rseq n : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1)
        Filter.atTop (nhds (∫⁻ t : Circle1, ‖g (boundaryPoint t)‖ₑ ^ p ∂haar1)) := by
      refine MeasureTheory.tendsto_lintegral_of_dominated_convergence
        (fun _ => M) ?_ (fun n => ae_of_all _ (hbound n)) (by simp [M]) ?_
      · intro n
        refine ((hc.comp_continuous (continuous_const.mul continuous_boundaryPoint) (fun t => by
          rw [Metric.mem_closedBall, dist_zero_right, Pi.mul_apply, norm_mul, norm_boundaryPoint, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrseq_mem n).1]
          exact (hrseq_mem n).2.le)).measurable.eNorm).pow_const p
      · filter_upwards with t
        have hcomp_lim : Filter.Tendsto (fun n => g ((rseq n : ℂ) * boundaryPoint t))
            Filter.atTop (nhds (g (boundaryPoint t))) := by
          have hc1 : ContinuousWithinAt g (Metric.closedBall (0 : ℂ) 1) (boundaryPoint t) :=
            hc (boundaryPoint t) (by rw [Metric.mem_closedBall, dist_zero_right, norm_boundaryPoint])
          refine hc1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
          · simpa using (htend.ofReal).mul_const (boundaryPoint t)
          · exact Filter.Eventually.of_forall (fun n => by
              rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_boundaryPoint, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrseq_mem n).1]
              exact (hrseq_mem n).2.le)
        exact ((ENNReal.continuous_rpow_const.comp continuous_eNorm).tendsto _).comp hcomp_lim
    refine le_of_tendsto hlim ?_
    exact Filter.Eventually.of_forall (fun n => by
      unfold hardyPower
      exact le_iSup (fun r : Set.Ioo (0 : ℝ) 1 =>
        ∫⁻ t : Circle1, ‖g ((r.1 : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1) ⟨rseq n, hrseq_mem n⟩)
  exact le_antisymm (hle.trans (by rw [hclosed, heq])) hge

lemma mvPoly_hardy_slice_integral {d : ℕ} {p : ℝ} (hp : 0 < p) (j : Fin (d + 1))
    (F : MvPolynomial (Fin (d + 1)) ℂ) :
    ∫⁻ v : Torus d,
        hardyPower p (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F)
          ∂torusMeasure d =
      polyHardy p (fun w => MvPolynomial.eval w F) := by
  have hFd : DifferentiableOn ℂ (fun w => MvPolynomial.eval w F) (polydisc (d + 1)) :=
    (mvPoly_eval_differentiable F).differentiableOn
  have hFc : ContinuousOn (fun w => MvPolynomial.eval w F) (closedPolydisc (d + 1)) :=
    (mvPoly_eval_continuous F).continuousOn
  rw [hardy_closed_boundary hFd hFc hp]
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => haar1) j
  have hslice_eq : ∀ v : Torus d,
      hardyPower p (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) =
        ∫⁻ η : Circle1,
          ‖MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) (boundaryPoint η) (boundaryValues v)) F‖ₑ ^ p ∂haar1 := by
    intro v
    have hpoly_eq : ∀ u : ℂ, MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F =
        Polynomial.eval u (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F)) := by
      intro u
      have hev := slicePoly_eval j F (j.insertNth (α := fun _ => ℂ) u (boundaryValues v))
      have hrem : j.removeNth (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) = boundaryValues v := by
        ext k
        simp [Fin.removeNth]
      have hins : (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) j = u :=
        Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _
      rwa [hrem, hins] at hev
    simp_rw [hpoly_eq]
    exact hardyPower_eq_boundary_of_continuousOn hp
      (Polynomial.differentiable _).differentiableOn (Polynomial.continuous _).continuousOn
  simp_rw [hslice_eq]
  have hm_bv : Measurable (fun u : Torus (d + 1) => ‖MvPolynomial.eval (boundaryValues u) F‖ₑ ^ p) :=
    (((mvPoly_eval_continuous F).measurable.comp (measurable_boundaryValues (d + 1))).eNorm).pow_const p
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j).symm
  have hae_prod : AEMeasurable (fun q : Circle1 × Torus d =>
      ‖MvPolynomial.eval (boundaryValues (e q)) F‖ₑ ^ p)
      (haar1.prod (torusMeasure d)) :=
    (hm_bv.comp e.measurable).aemeasurable
  have hmp_eq : ∫⁻ u : Torus (d + 1), ‖MvPolynomial.eval (ray u 1) F‖ₑ ^ p ∂torusMeasure (d + 1) =
      ∫⁻ q : Circle1 × Torus d,
        ‖MvPolynomial.eval (boundaryValues (e q)) F‖ₑ ^ p ∂(haar1.prod (torusMeasure d)) := by
    simp_rw [ray_one_eq_boundaryValues]
    exact (hmp.symm.lintegral_comp hm_bv).symm
  rw [hmp_eq, lintegral_prod_symm _ hae_prod]
  refine lintegral_congr (fun v => lintegral_congr (fun η => ?_))
  have hbv : ∀ v : Torus d, ∀ η : Circle1,
      boundaryValues (e (η, v)) = j.insertNth (α := fun _ => ℂ) (boundaryPoint η) (boundaryValues v) := by
    intro v η
    have hev : e (η, v) = j.insertNth η v := by
      have hfun := MeasurableEquiv.piFinSuccAbove_symm_apply (fun _ : Fin (d + 1) => Circle1) j
      exact congrFun hfun (η, v)
    ext k
    rw [boundaryValues, hev]
    by_cases hk : k = j
    · subst hk
      simp [Fin.insertNth_apply_same]
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hk
      subst hi
      simp [boundaryValues, Fin.insertNth_apply_succAbove]
  simp_rw [hbv]

lemma discWindowTestBound_of_lt_top {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ)) {p s : ℝ}
    (j : Fin (d + 1)) (hA : oneCoordinateTestPowerConstant μ p s j ≠ ⊤) :
    ∃ M, DiscWindowTestBound μ (Measure.map boundaryValues (torusMeasure d))
      (fun w => w j) j.removeNth (fun f => ∃ P, f = fun w => MvPolynomial.eval w P) p s M := by
  have hlt : oneCoordinateTestPowerConstant μ p s j < ⊤ := lt_top_iff_ne_top.mpr hA
  unfold oneCoordinateTestPowerConstant at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨⟨M, hM⟩, _⟩ := hlt
  exact ⟨M, hM⟩

lemma deriv_ball_bound_uniform {d : ℕ} {p ρ₀ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ₀) (hρ1 : ρ₀ < 1)
    (j : Fin (d + 1)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : MvPolynomial (Fin (d + 1)) ℂ) {u : ℂ}, ‖u‖ ≤ ρ₀ →
      ∫⁻ v : Torus d,
          ‖deriv (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F) u‖ₑ ^ p
          ∂torusMeasure d ≤
        C * polyHardy p (fun w => MvPolynomial.eval w F) := by
  let δ : ℝ := (1 - ρ₀) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let c₀ : ℝ := max 7 (4 / (1 - ρ₀))
  have hc₀ : 7 ≤ c₀ := le_max_left _ _
  have hc₀_ge : 4 / (1 - ρ₀) ≤ c₀ := le_max_right _ _
  obtain ⟨C₁, hC₁_top, hC₁⟩ := eq_area (p := p) (c := c₀) hp hc₀
  let C_δ : ℝ≥0∞ := ENNReal.ofReal ((δ ^ 2)⁻¹) ^ (p / 2)
  have hC_δ_top : C_δ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨C_δ * C₁, ENNReal.mul_ne_top hC_δ_top hC₁_top, ?_⟩
  intro F u hu
  have hpt : ∀ v : Torus d,
      ‖deriv (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F) u‖ₑ ^ p ≤
        C_δ * C₁ * hardyPower p (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F) := by
    intro v
    let g : ℂ → ℂ := fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F
    have hg_poly : g = fun w =>
        Polynomial.eval w (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F)) := by
      ext w
      have hev := slicePoly_eval j F (j.insertNth (α := fun _ => ℂ) w (boundaryValues v))
      have hrem : j.removeNth (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) = boundaryValues v := by
        ext k
        simp [Fin.removeNth]
      have hins : (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) j = w :=
        Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _
      rwa [hrem, hins] at hev
    have hg_diff : Differentiable ℂ g := by
      rw [hg_poly]
      exact Polynomial.differentiable _
    have hg_cont : Continuous g := by
      rw [hg_poly]
      exact Polynomial.continuous _
    let G : (Fin 1 → ℂ) → ℂ := fun z => g (z 0)
    have hGd : DifferentiableOn ℂ G (polydisc 1) :=
      hg_diff.differentiableOn.comp (differentiable_apply 0).differentiableOn (fun _ _ => Set.mem_univ _)
    have hGc : ContinuousOn G (closedPolydisc 1) :=
      hg_cont.continuousOn.comp (continuous_apply 0).continuousOn (fun _ _ => Set.mem_univ _)
    have hpoly_G : polyHardy p G = hardyPower p g := by
      rw [hardy_closed_boundary hGd hGc hp,
        hardyPower_eq_boundary_of_continuousOn hp hg_diff.differentiableOn hg_cont.continuousOn]
      have hmp2 : MeasurePreserving (fun x : Torus 1 => x 0) (torusMeasure 1) haar1 := by
        simpa [torusMeasure] using MeasureTheory.measurePreserving_eval (fun _ : Fin 1 => haar1) 0
      have hm_bd : Measurable (fun t : Circle1 => ‖g (boundaryPoint t)‖ₑ ^ p) :=
        ((hg_cont.comp continuous_boundaryPoint).measurable.eNorm).pow_const p
      simpa [G, ray] using hmp2.lintegral_comp hm_bd
    have hsliced_le : slicedArea p c₀ G ≤ C₁ * polyHardy p G :=
      le_trans le_add_self (hC₁ 1 G hGd).2
    have hcone_bound : ∀ a₁ : Torus 1, ∀ η : Circle1,
        ‖deriv g u‖ₑ ^ p ≤ C_δ * coneEnergyAt c₀ a₁ η G ^ (p / 2) := by
      intro a₁ η
      let ζ : ℂ := boundaryPoint (a₁ 0)
      have hζ : ‖ζ‖ = 1 := norm_boundaryPoint _
      let u' : ℂ := u * ζ⁻¹
      have hu' : ‖u'‖ ≤ ρ₀ := by
        simpa [u', norm_mul, norm_inv, hζ] using hu
      let h : ℂ → ℂ := deriv (slice G a₁)
      have hh_eq : ∀ w : ℂ, h w = deriv g (w * ζ) * ζ := by
        intro w
        have h1 : HasDerivAt (fun x : ℂ => x * ζ) ζ w := by
          simpa using (hasDerivAt_id w).mul_const ζ
        have h2 : HasDerivAt (fun x : ℂ => g (x * ζ)) (deriv g (w * ζ) * ζ) w := by
          convert (hg_diff (w * ζ)).hasDerivAt.comp w h1
          rfl
        exact h2.deriv
      have hh_ana : AnalyticOnNhd ℂ h (Metric.closedBall u' δ) := by
        have h_diff : Differentiable ℂ h := by
          have : h = fun w => deriv g (w * ζ) * ζ := funext hh_eq
          rw [this]
          have hdg : Differentiable ℂ (deriv g) := by
            rw [show deriv g = fun w => Polynomial.eval w (Polynomial.derivative
                (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F))) by
              ext w
              rw [hg_poly, Polynomial.deriv]]
            exact Polynomial.differentiable _
          exact (hdg.comp (differentiable_id.mul_const ζ)).mul_const ζ
        exact fun w _ => h_diff.differentiableOn.analyticOnNhd isOpen_univ w (Set.mem_univ _)
      have hsub := lintegral_ball_areaMeasure_submean hδ hh_ana
      have hball_sub : Metric.ball u' δ ⊆ cone c₀ η := by
        intro w hw
        have hw_norm : ‖w‖ < ρ₀ + δ := by
          have hdist : ‖w - u'‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          calc
            ‖w‖ = ‖(w - u') + u'‖ := by ring_nf
            _ ≤ ‖w - u'‖ + ‖u'‖ := norm_add_le _ _
            _ < δ + ρ₀ := add_lt_add_of_lt_of_le hdist hu'
            _ = ρ₀ + δ := add_comm _ _
        have hw_disc : ‖w‖ < 1 := by
          dsimp [δ] at hw_norm
          linarith
        have h1w : (1 - ρ₀) / 2 < 1 - ‖w‖ := by
          dsimp [δ] at hw_norm
          linarith
        have hconc : ‖w - boundaryPoint η‖ < c₀ * (1 - ‖w‖) := by
          have h2 : ‖w - boundaryPoint η‖ < 2 := by
            calc
              ‖w - boundaryPoint η‖ ≤ ‖w‖ + ‖boundaryPoint η‖ := norm_sub_le _ _
              _ < 2 := by rw [norm_boundaryPoint]; linarith [hw_disc]
          have hc4 : (2 : ℝ) < c₀ * (1 - ‖w‖) := by
            calc
              (2 : ℝ) = (4 / (1 - ρ₀)) * ((1 - ρ₀) / 2) := by
                have : 1 - ρ₀ ≠ 0 := sub_ne_zero.mpr hρ1.ne'
                field_simp
                norm_num
              _ < c₀ * (1 - ‖w‖) := by
                refine mul_lt_mul' hc₀_ge h1w (by linarith) (by positivity)
          exact h2.trans hc4
        exact ⟨hw_disc, hconc⟩
      have hderiv_norm : ‖deriv g u‖ ^ 2 = ‖h u'‖ ^ 2 := by
        have h1 : u' * ζ = u := by
          have hζ0 : ζ ≠ 0 := by
            intro hz
            rw [hz, norm_zero] at hζ
            norm_num at hζ
          simp [u', hζ0]
        rw [hh_eq u', h1, norm_mul, hζ, mul_one]
      have hh_cont : Continuous h := by
        have : h = fun w => deriv g (w * ζ) * ζ := funext hh_eq
        rw [this]
        have hdg : Continuous (deriv g) := by
          rw [show deriv g = fun w => Polynomial.eval w (Polynomial.derivative
              (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F))) by
            ext w
            rw [hg_poly, Polynomial.deriv]]
          exact Polynomial.continuous _
        exact (hdg.comp (continuous_id.mul continuous_const)).mul continuous_const
      have h_int_le : ∫ w in Metric.ball u' δ, ‖h w‖ ^ 2 ∂areaMeasure ≤
          ∫ w in cone c₀ η, ‖h w‖ ^ 2 ∂areaMeasure := by
        refine setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hball_sub)
        have hsub1 : cone c₀ η ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
          simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖w‖ < 1 from hw.1).le
        have hint_vol : IntegrableOn (fun w => ‖h w‖ ^ 2) (cone c₀ η) volume :=
          (hh_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set hsub1
        rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
        exact hint_vol.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
      have hr_le : ‖deriv g u‖ ^ 2 ≤ (δ ^ 2)⁻¹ * ∫ w in cone c₀ η, ‖h w‖ ^ 2 ∂areaMeasure := by
        rw [hderiv_norm]
        exact hsub.trans (mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr (sq_nonneg δ)))
      have hen_le : ‖deriv g u‖ₑ ^ 2 ≤
          ENNReal.ofReal ((δ ^ 2)⁻¹) * ∫⁻ w in cone c₀ η, ‖h w‖ₑ ^ 2 ∂areaMeasure := by
        have h_eq_int : ∫⁻ w in cone c₀ η, ‖h w‖ₑ ^ 2 ∂areaMeasure =
            ENNReal.ofReal (∫ w in cone c₀ η, ‖h w‖ ^ 2 ∂areaMeasure) := by
          have hsub1 : cone c₀ η ⊆ Metric.closedBall (0 : ℂ) 1 := fun w hw => by
            simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖w‖ < 1 from hw.1).le
          have hint_vol : IntegrableOn (fun w => ‖h w‖ ^ 2) (cone c₀ η) volume :=
            (hh_cont.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set hsub1
          have hint_cone : IntegrableOn (fun w => ‖h w‖ ^ 2) (cone c₀ η) areaMeasure := by
            rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
            exact hint_vol.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
          have hsq : ∀ w : ℂ, ‖h w‖ₑ ^ 2 = ENNReal.ofReal (‖h w‖ ^ 2) := fun w => by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          simp_rw [hsq]
          exact (ofReal_integral_eq_lintegral_ofReal hint_cone (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
        rw [h_eq_int, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg δ)),
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hr_le
      have hp2 : (‖deriv g u‖ₑ ^ 2) ^ (p / 2) = ‖deriv g u‖ₑ ^ p := by
        have : ‖deriv g u‖ₑ ^ (2 : ℕ) = ‖deriv g u‖ₑ ^ (2 : ℝ) := by norm_cast
        rw [this, ← ENNReal.rpow_mul]
        congr 1
        ring
      rw [← hp2]
      calc
        (‖deriv g u‖ₑ ^ 2) ^ (p / 2)
          ≤ (ENNReal.ofReal ((δ ^ 2)⁻¹) * ∫⁻ w in cone c₀ η, ‖h w‖ₑ ^ 2 ∂areaMeasure) ^ (p / 2) :=
            ENNReal.rpow_le_rpow hen_le (by positivity)
        _ = C_δ * coneEnergyAt c₀ a₁ η G ^ (p / 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
            rfl
    have hprob : coneProduct 1 Set.univ = 1 := by
      have : IsProbabilityMeasure (coneProduct 1) := by
        unfold coneProduct torusMeasure
        infer_instance
      exact measure_univ
    calc
      ‖deriv g u‖ₑ ^ p
        = ∫⁻ _ : Torus 1 × Circle1, ‖deriv g u‖ₑ ^ p ∂coneProduct 1 := by simp [hprob]
      _ ≤ ∫⁻ a : Torus 1 × Circle1, C_δ * coneEnergyAt c₀ a.1 a.2 G ^ (p / 2) ∂coneProduct 1 :=
          lintegral_mono (fun a => hcone_bound a.1 a.2)
      _ = C_δ * ∫⁻ a : Torus 1 × Circle1, coneEnergyAt c₀ a.1 a.2 G ^ (p / 2) ∂coneProduct 1 :=
          lintegral_const_mul' _ _ hC_δ_top
      _ = C_δ * slicedArea p c₀ G := by rw [area_as_product hGd p c₀]
      _ ≤ C_δ * (C₁ * polyHardy p G) := by gcongr
      _ = C_δ * C₁ * hardyPower p g := by rw [hpoly_G]; ring
  calc
    ∫⁻ v : Torus d, ‖deriv (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F) u‖ₑ ^ p
        ∂torusMeasure d
      ≤ ∫⁻ v : Torus d, C_δ * C₁ * hardyPower p (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F)
          ∂torusMeasure d := lintegral_mono hpt
    _ = C_δ * C₁ * ∫⁻ v : Torus d,
          hardyPower p (fun w => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) w (boundaryValues v)) F) ∂torusMeasure d :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC_δ_top hC₁_top)
    _ = C_δ * C₁ * polyHardy p (fun w => MvPolynomial.eval w F) := by
        rw [mvPoly_hardy_slice_integral hp j F]

lemma mesh_finset_slice_bound_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    let c : ℝ := 8 * (Real.pi + 1)
    let r : ℝ := min (1 / 2 : ℝ) (p / 2)
    let L : ℕ := Nat.ceil (2 / r) + 1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
        DifferentiableOn ℂ Φ (polydisc m) → Set.MapsTo Φ (polydisc m) (polydisc (d + 1)) →
        ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ},
          Filter.Tendsto σ Filter.atTop Filter.atTop →
          (∀ᵐ u ∂torusMeasure m, Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n))))
            Filter.atTop (nhds (W u))) →
          (∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1)) →
          ∀ j : Fin (d + 1),
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤ →
            ∀ (S : Finset (ℕ × ℤ × ℤ)), (∀ q ∈ S, q.2 ∈ activeMesh q.1) →
            ∀ (s₀ : ℝ), 0 < s₀ → s₀ ≤ 1 → (∀ q ∈ S, scaleWidth q.1 ≤ s₀) →
            ∀ (F : MvPolynomial (Fin (d + 1)) ℂ),
              ∫⁻ y : Torus m × Circle1,
                  squareEnergy (areaMeasure.restrict (cone c y.2))
                    ((⋃ q ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}).indicator
                      (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                        deriv (fun u' => Polynomial.eval u'
                          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                          (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤
                C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
                  oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r) *
                  polyHardy p (fun w => MvPolynomial.eval w F) := by
  intro c r L
  have hc : 7 ≤ c := by
    dsimp [c]
    linarith [Real.pi_pos]
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hrp : r < p := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hp)
  have hr1 : r ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hLr : (1 : ℝ) < (L : ℝ) * r := by
    have hceil : 2 / r ≤ (Nat.ceil (2 / r) : ℝ) := Nat.le_ceil _
    have hL_ge : 2 / r + 1 ≤ (L : ℝ) := by
      dsimp [L]
      push_cast
      linarith
    calc
      (1 : ℝ) < 2 + r := by linarith
      _ = (2 / r + 1) * r := by field_simp [hr.ne']
      _ ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_right hL_ge hr.le
  obtain ⟨K₁, hK₁_top, hK₁⟩ := polynomialWindowPeak_separation_pullback_uniform (p := p) (c := c) hp hc L
  obtain ⟨K₂, hK₂_top, hK₂_uniform⟩ := polynomialWindowPeak_pout_uniform (d := d) hr hrp hr1 L
  obtain ⟨C₃, hC₃_top, hC₃⟩ := mesh_input_hardy_uniform (p := p) (c := c) hp hc
  let K₂' := K₂ ^ (p / r)
  have hK₂'_top : K₂' ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂_top
  let C_tot : ℝ≥0∞ := (256 : ℝ≥0∞) ^ (p / 2) * K₁ * K₂' * C₃
  have hC_tot_top : C_tot ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) hK₁_top) hK₂'_top) hC₃_top
  refine ⟨C_tot, hC_tot_top, ?_⟩
  intro m Φ hd hΦ W σ hσ htrace hμ j hA1 S hS s₀ hs₀_pos hs₀_le hs₀ F
  obtain ⟨M₁, hM₁⟩ := discWindowTestBound_of_lt_top (Measure.map W (torusMeasure m)) j hA1
  have hK₂ := hK₂_uniform (Measure.map W (torusMeasure m)) hμ j ⟨M₁, hM₁⟩
  let N : ℕ := S.card
  let e : Fin N ≃ S := S.equivFin.symm
  let q : Fin N → ℕ × ℤ × ℤ := fun i => (e i).1
  let t : Fin N → ℝ := fun i => scaleWidth (q i).1
  let a : Fin N → ℝ := fun i => cellArcAngle (q i)
  let center : Fin N → ℂ := fun i => cellCenter (q i)
  let E : Torus m → Fin N → Set ℂ := fun u i => {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell (q i).1 (q i).2}
  have hU_eq : ∀ u : Torus m, (⋃ q₀ ∈ S, {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q₀.1 q₀.2}) =
      ⋃ i : Fin N, E u i := by
    intro u
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨q₀, hq₀, hz⟩
      exact ⟨e.symm ⟨q₀, hq₀⟩, by simpa [E, q] using hz⟩
    · rintro ⟨i, hz⟩
      exact ⟨q i, (e i).2, hz⟩
  have ht_pos : ∀ i : Fin N, 0 < t i := fun i => scaleWidth_pos _
  have ht_le_s₀ : ∀ i : Fin N, t i ≤ s₀ := fun i => hs₀ (q i) (e i).2
  have ht_le_one : ∀ i : Fin N, t i ≤ 1 := fun i => scaleWidth_le_one _
  obtain ⟨n, Q, hQ⟩ := polynomial_slice_derivative_cell_coordinates center (fun i => t i / 8) (slicePoly j F)
  let P_cell : Torus m × Circle1 → ℂ → ℂ → ℂ := fun y z u' =>
    deriv (fun u : ℂ => Polynomial.eval u (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u'
  let v_cell : Torus m × Circle1 → ℂ → ℂ := fun y z => deriv (fun w => Φ (ray y.1 w) j) z
  let u_cell : Torus m × Circle1 → ℂ → ℂ := fun y z => Φ (ray y.1 z) j
  let a_cell : Torus m × Circle1 → Fin N × Fin n → ℂ → ℂ := fun y ik z =>
    MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q ik.1 ik.2)
  have ha_cell : ∀ᵐ y : Torus m × Circle1 ∂coneProduct m,
      ∀ᵐ z : ℂ ∂areaMeasure.restrict (cone c y.2), ∀ i : Fin N, z ∈ E y.1 i →
        dist (u_cell y z) (center i) ≤ t i / 32 ∧
        DifferentiableOn ℂ (P_cell y z) (Metric.closedBall (center i) (t i / 8)) ∧
        ∑ k : Fin n, ‖a_cell y (i, k) z‖ ^ 2 =
          ∫ w in Metric.ball (center i) (t i / 8), ‖P_cell y z w‖ ^ 2 ∂areaMeasure := by
    refine ae_of_all _ (fun y => ae_of_all _ (fun z i hz => ?_))
    refine ⟨meshCell_dist_le hz.2, ?_, hQ i (j.removeNth (Φ (ray y.1 z)))⟩
    have hpol_d : Differentiable ℂ (P_cell y z) := by
      have hpeq : P_cell y z = fun u' => Polynomial.eval u' (Polynomial.derivative
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) := by
        ext u'
        simp only [P_cell, Polynomial.deriv]
      rw [hpeq]
      exact Polynomial.differentiable _
    exact hpol_d.differentiableOn
  have h_ud_open : IsOpen unitDisc := isOpen_lt continuous_norm continuous_const
  have hE_meas : ∀ u : Torus m, ∀ i : Fin N, MeasurableSet (E u i) := by
    intro u i
    have hΦ_ray : ContinuousOn (fun z => Φ (ray u z) j) unitDisc := by
      have hd_ray : Differentiable ℂ (ray u) :=
        differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
      have hcomp := hd.comp hd_ray.differentiableOn (ray_maps u)
      exact ((continuous_apply j).continuousOn.comp hcomp.continuousOn (fun _ _ => Set.mem_univ _))
    have hcont_res : Continuous (unitDisc.domRestrict fun z => Φ (ray u z) j) :=
      continuousOn_iff_continuous_domRestrict.mp hΦ_ray
    have hmeas_res : MeasurableSet ((unitDisc.domRestrict fun z => Φ (ray u z) j) ⁻¹' meshCell (q i).1 (q i).2) :=
      (measurableSet_meshCell _ _).preimage hcont_res.measurable
    have hemb : MeasurableEmbedding (Subtype.val : unitDisc → ℂ) :=
      MeasurableEmbedding.subtype_coe h_ud_open.measurableSet
    have hEeq : E u i = Subtype.val '' ((unitDisc.domRestrict fun z => Φ (ray u z) j) ⁻¹' meshCell (q i).1 (q i).2) := by
      ext z
      simp only [E, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists, Set.domRestrict_apply]
      constructor
      · intro ⟨hz1, hz2⟩
        exact ⟨z, hz1, hz2, rfl⟩
      · rintro ⟨w, hw1, hw2, rfl⟩
        exact ⟨hw1, hw2⟩
    rw [hEeq]
    exact hemb.measurableSet_image.mpr hmeas_res
  have hg_meas : ∀ y : Torus m × Circle1, ∀ ik : Fin N × Fin n,
      AEMeasurable (fun z => ‖(E y.1 ik.1).indicator
        (fun w => v_cell y w * a_cell y ik w / (t ik.1 : ℂ)) z‖ₑ ^ 2)
        (areaMeasure.restrict (cone c y.2)) := by
    intro y ik
    have hd_ray : Differentiable ℂ (ray y.1) :=
      differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
    have hd_j : DifferentiableOn ℂ (fun w => Φ (ray y.1 w) j) unitDisc := by
      have hcomp := hd.comp hd_ray.differentiableOn (ray_maps y.1)
      have hproj : Differentiable ℂ (fun x : Fin (d + 1) → ℂ => x j) :=
        differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j
      simpa only [Function.comp_def] using hproj.comp_differentiableOn hcomp
    have hana : AnalyticOnNhd ℂ (fun w => Φ (ray y.1 w) j) unitDisc :=
      hd_j.analyticOnNhd h_ud_open
    have hv_cont : ContinuousOn (v_cell y) unitDisc := hana.deriv.continuousOn
    have ha_cont : ContinuousOn (a_cell y ik) unitDisc := by
      refine (mvPoly_eval_continuous (Q ik.1 ik.2)).continuousOn.comp ?_ (fun _ _ => Set.mem_univ _)
      have hrem_cont : Continuous (j.removeNth (α := fun _ => ℂ)) :=
        continuous_pi (fun k => continuous_apply (j.succAbove k))
      exact hrem_cont.continuousOn.comp (hd.continuousOn.comp hd_ray.continuous.continuousOn (ray_maps y.1))
        (fun _ _ => Set.mem_univ _)
    have hquot_cont : ContinuousOn (fun w => v_cell y w * a_cell y ik w / (t ik.1 : ℂ)) unitDisc :=
      (hv_cont.mul ha_cont).div_const _
    have h_aem_unit : AEMeasurable
        (fun w => v_cell y w * a_cell y ik w / (t ik.1 : ℂ)) (areaMeasure.restrict unitDisc) :=
      (hquot_cont.aestronglyMeasurable h_ud_open.measurableSet).aemeasurable
    have hcone_sub : cone c y.2 ⊆ unitDisc := fun z hz => hz.1
    have h_aem_cone : AEMeasurable
        (fun w => v_cell y w * a_cell y ik w / (t ik.1 : ℂ)) (areaMeasure.restrict (cone c y.2)) :=
      h_aem_unit.mono_measure (Measure.restrict_mono hcone_sub le_rfl)
    exact ((h_aem_cone.indicator (hE_meas y.1 ik.1)).eNorm).pow_const 2
  have hstep1 := cell_union_vector_area (coneProduct m) (fun y => areaMeasure.restrict (cone c y.2))
    hp t ht_pos center (fun y i => E y.1 i) u_cell v_cell P_cell a_cell ha_cell hg_meas
  have hU_match : ∫⁻ y : Torus m × Circle1,
      squareEnergy (areaMeasure.restrict (cone c y.2))
        ((⋃ q₀ ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q₀.1 q₀.2}).indicator
          (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
            deriv (fun u' => Polynomial.eval u'
              (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
              (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m =
      ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone c y.2))
          ((⋃ i : Fin N, E y.1 i).indicator (fun z => P_cell y z (u_cell y z) * v_cell y z)) ^ (p / 2)
            ∂coneProduct m := by
    refine lintegral_congr (fun y => ?_)
    have hS_eq : (⋃ q₀ ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q₀.1 q₀.2}) =
        ⋃ i : Fin N, E y.1 i := hU_eq y.1
    rw [hS_eq]
    congr 2
    ext z
    by_cases hz : z ∈ ⋃ i : Fin N, E y.1 i
    · simp only [Set.indicator_of_mem hz]
      ring
    · simp [Set.indicator_of_notMem hz]
  let e_prod : Fin N × Fin n ≃ Fin (N * n) := finProdFinEquiv
  let a' : Fin (N * n) → ℝ := fun m_idx => a (e_prod.symm m_idx).1
  let t' : Fin (N * n) → ℝ := fun m_idx => t (e_prod.symm m_idx).1
  let P' : Fin (N * n) → MvPolynomial (Fin d) ℂ := fun m_idx => Q (e_prod.symm m_idx).1 (e_prod.symm m_idx).2
  let E' : Torus m → Fin (N * n) → Set ℂ := fun u m_idx => E u (e_prod.symm m_idx).1
  have hstep1_reindex :
      familyAreaPower (coneProduct m) (fun y => areaMeasure.restrict (cone c y.2)) p
        (fun y ik => (E y.1 ik.1).indicator (fun z => v_cell y z * a_cell y ik z / (t ik.1 : ℂ))) =
      familyAreaPower (coneProduct m) (fun y => areaMeasure.restrict (cone c y.2)) p
        (fun y m_idx => (E' y.1 m_idx).indicator (fun z =>
          deriv (fun w => Φ (ray y.1 w) j) z * MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (P' m_idx) /
            (t' m_idx : ℂ))) := by
    unfold familyAreaPower familyEnergy
    refine lintegral_congr (fun y => ?_)
    congr 1
    exact (Equiv.sum_comp e_prod.symm (fun ik : Fin N × Fin n =>
      squareEnergy (areaMeasure.restrict (cone c y.2))
        ((E y.1 ik.1).indicator (fun z => v_cell y z * a_cell y ik z / (t ik.1 : ℂ))))).symm
  have hstep2 := hK₁ (N := N * n) (Φ := Φ) hd hΦ hσ htrace j a' t'
    (fun m_idx => ⟨ht_pos _, ht_le_one _⟩) P' E'
    (fun u m_idx z hz => meshCell_mem_discWindow hz.2)
  have hpeak_eq : ∫⁻ w : Fin (d + 1) → ℂ,
      ‖peakVector L a' t' (discAngle (w j)) ‖w j‖ fun m_idx => MvPolynomial.eval (j.removeNth w) (P' m_idx)‖ₑ ^ p
        ∂Measure.map W (torusMeasure m) =
      vectorPower (Measure.map W (torusMeasure m)) p
        (fun w m_idx => polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w) := by
    unfold vectorPower
    refine lintegral_congr (fun w => ?_)
    rw [euclidean_enorm_power _ hp.le]
    have hvar : ENNReal.ofReal (variance (fun m_idx => polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w)) =
        ∑ m_idx : Fin (N * n), ‖polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w‖ₑ ^ 2 := by
      unfold variance
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl (fun m_idx _ => ?_)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hvar]
    refine congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun m_idx _ => ?_)
    have hpv : (peakVector L a' t' (discAngle (w j)) ‖w j‖
        (fun m_idx => MvPolynomial.eval (j.removeNth w) (P' m_idx))) m_idx =
        polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w := by
      simp only [peakVector, polynomialWindowPeak, mul_boundaryPoint_discAngle]
    rw [hpv]
  have hstep3_r := hK₂ s₀ (N * n) a' t' P' (fun m_idx => ⟨ht_pos _, ht_le_s₀ _, ht_le_one _⟩)
  have hstep3 : vectorPower (Measure.map W (torusMeasure m)) p
        (fun w m_idx => polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w) ≤
      K₂' * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun m_idx => circleArc (a' m_idx) (t' m_idx)) (fun m_idx w => MvPolynomial.eval w (P' m_idx)) *
        (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
          oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r) := by
    have hpow := ENNReal.rpow_le_rpow hstep3_r (show (0 : ℝ) ≤ p / r by positivity)
    have hrp_inv : (r / p) * (p / r) = 1 := by field_simp [hr.ne', hp.ne']
    rw [← ENNReal.rpow_mul, hrp_inv, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, hrp_inv, ENNReal.rpow_one] at hpow
    exact hpow
  have harc_le : arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun m_idx => circleArc (a' m_idx) (t' m_idx)) (fun m_idx w => MvPolynomial.eval w (P' m_idx)) ≤
      C₃ * polyHardy p (fun w => MvPolynomial.eval w F) := by
    have harc_bd := arcFamilyPower_polydisc_boundary p j (fun m_idx => circleArc (a' m_idx) (t' m_idx))
      (fun m_idx => measurable_circleArc _ _) (fun m_idx w => MvPolynomial.eval w (P' m_idx))
      (fun m_idx => (mvPoly_eval_continuous (P' m_idx)).measurable)
    rw [harc_bd]
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => haar1) j
    let e_tor := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j).symm
    have h_integrand_meas : Measurable (fun x : Torus (d + 1) =>
        (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
          (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth x)) (P' m_idx)‖ₑ ^ 2) (x j)) ^ (p / 2)) := by
      refine Measurable.pow_const (Finset.measurable_sum Finset.univ fun m_idx _ => ?_) _
      have h_rem : Measurable (fun x : Torus (d + 1) => j.removeNth x) :=
        measurable_pi_iff.mpr (fun k => measurable_pi_apply (j.succAbove k))
      have h_val : Measurable (fun x : Torus (d + 1) =>
          ‖MvPolynomial.eval (boundaryValues (j.removeNth x)) (P' m_idx)‖ₑ ^ 2) :=
        (((mvPoly_eval_continuous (P' m_idx)).measurable.comp ((measurable_boundaryValues d).comp h_rem)).eNorm).pow_const 2
      have h_ind_meas : MeasurableSet {x : Torus (d + 1) | x j ∈ circleArc (a' m_idx) (t' m_idx)} :=
        (measurable_circleArc _ _).preimage (measurable_pi_apply j)
      simpa only [Set.indicator] using Measurable.ite h_ind_meas h_val measurable_const
    have hae_prod : AEMeasurable (fun q : Circle1 × Torus d =>
        (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
          (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth (e_tor q))) (P' m_idx)‖ₑ ^ 2)
          ((e_tor q) j)) ^ (p / 2)) (haar1.prod (torusMeasure d)) :=
      (h_integrand_meas.comp e_tor.measurable).aemeasurable
    have h_mp_eq : ∫⁻ x : Torus (d + 1),
        (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
          (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth x)) (P' m_idx)‖ₑ ^ 2) (x j)) ^ (p / 2)
          ∂torusMeasure (d + 1) =
        ∫⁻ q : Circle1 × Torus d,
        (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
          (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth (e_tor q))) (P' m_idx)‖ₑ ^ 2)
          ((e_tor q) j)) ^ (p / 2) ∂(haar1.prod (torusMeasure d)) :=
      (hmp.symm.lintegral_comp h_integrand_meas).symm
    rw [h_mp_eq, lintegral_prod_symm _ hae_prod]
    have h_split : ∀ v : Torus d,
        ∫⁻ η : Circle1,
          (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
            (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth (e_tor (η, v)))) (P' m_idx)‖ₑ ^ 2)
            ((e_tor (η, v)) j)) ^ (p / 2) ∂haar1 ≤
          C₃ * hardyPower p (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) := by
      classical
      intro v
      have hev_tor : (fun η : Circle1 => e_tor (η, v)) =
          fun η : Circle1 => j.insertNth (α := fun _ => Circle1) η v := by
        ext η k
        exact congrArg (fun f => f k) (congrFun
          (MeasurableEquiv.piFinSuccAbove_symm_apply (fun _ : Fin (d + 1) => Circle1) j) (η, v))
      have h_inner_eq : ∀ η : Circle1,
          ∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
            (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth (e_tor (η, v)))) (P' m_idx)‖ₑ ^ 2)
            ((e_tor (η, v)) j) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N => η ∈ circleArc (a i) (t i)),
            ∫⁻ z in Metric.ball (center i) (t i / 8),
              ‖deriv (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) z‖ₑ ^ 2
                ∂areaMeasure := by
        intro η
        have h_et_j : (e_tor (η, v)) j = η := by
          rw [congrFun hev_tor η]
          exact Fin.insertNth_apply_same _ _ _
        have h_et_rem : j.removeNth (e_tor (η, v)) = v := by
          ext k
          rw [Fin.removeNth, congrFun hev_tor η]
          exact Fin.insertNth_apply_succAbove _ _ _ _
        rw [h_et_j, h_et_rem]
        rw [← Equiv.sum_comp e_prod]
        simp only [a', t', P', Equiv.symm_apply_apply]
        rw [Fintype.sum_prod_type]
        have h_group : ∀ i : Fin N,
            (∑ k : Fin n, (circleArc (a i) (t i)).indicator
              (fun _ => ‖MvPolynomial.eval (boundaryValues v) (Q i k)‖ₑ ^ 2) η) =
            (circleArc (a i) (t i)).indicator (fun _ =>
              ∫⁻ z in Metric.ball (center i) (t i / 8),
                ‖deriv (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) z‖ₑ ^ 2
                  ∂areaMeasure) η := by
          intro i
          by_cases hη : η ∈ circleArc (a i) (t i)
          · simp only [Set.indicator_of_mem hη]
            have hQi := hQ i (boundaryValues v)
            have h_lhs_ofReal : ∑ k : Fin n, ‖MvPolynomial.eval (boundaryValues v) (Q i k)‖ₑ ^ 2 =
                ENNReal.ofReal (∑ k : Fin n, ‖MvPolynomial.eval (boundaryValues v) (Q i k)‖ ^ 2) := by
              rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            have h_rhs_ofReal : ∫⁻ z in Metric.ball (center i) (t i / 8),
                ‖deriv (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) z‖ₑ ^ 2
                  ∂areaMeasure =
                ENNReal.ofReal (∫ z in Metric.ball (center i) (t i / 8),
                  ‖deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F))) z‖ ^ 2
                    ∂areaMeasure) := by
              have hpoly_v : ∀ u : ℂ,
                  MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F =
                  Polynomial.eval u (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F)) := by
                intro u
                have hev := slicePoly_eval j F (j.insertNth (α := fun _ => ℂ) u (boundaryValues v))
                have hrem : j.removeNth (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) = boundaryValues v := by
                  ext k; simp [Fin.removeNth]
                have hins : (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) j = u :=
                  Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _
                rwa [hrem, hins] at hev
              simp_rw [hpoly_v]
              let dg := deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F)))
              have hdg_cont : Continuous dg := by
                have hdg_eq : dg = fun u => Polynomial.eval u (Polynomial.derivative
                    (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F))) :=
                  funext fun u => by dsimp [dg]; rw [Polynomial.deriv]
                rw [hdg_eq]
                exact Polynomial.continuous _
              have hint_ball : IntegrableOn (fun z => ‖dg z‖ ^ 2) (Metric.ball (center i) (t i / 8)) areaMeasure := by
                have hint_v : IntegrableOn (fun z => ‖dg z‖ ^ 2) (Metric.ball (center i) (t i / 8)) volume :=
                  (hdg_cont.norm.pow 2).continuousOn.integrableOn_compact
                    (isCompact_closedBall (center i) (t i / 8)) |>.mono_set Metric.ball_subset_closedBall
                rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
                exact hint_v.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
              change (∫⁻ z in Metric.ball (center i) (t i / 8), ‖dg z‖ₑ ^ 2 ∂areaMeasure) =
                ENNReal.ofReal (∫ z in Metric.ball (center i) (t i / 8), ‖dg z‖ ^ 2 ∂areaMeasure)
              have hsq : ∀ z : ℂ, ‖dg z‖ₑ ^ 2 = ENNReal.ofReal (‖dg z‖ ^ 2) := fun z => by
                rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              simp_rw [hsq]
              exact (ofReal_integral_eq_lintegral_ofReal hint_ball (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
            rw [h_lhs_ofReal, hQi, h_rhs_ofReal]
          · simp [Set.indicator_of_notMem hη]
        simp_rw [h_group]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs with hη
        · simp [Set.indicator_of_mem hη]
        · simp [Set.indicator_of_notMem hη]
      simp_rw [h_inner_eq]
      have hg_diff : DifferentiableOn ℂ
          (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) unitDisc := by
        have : (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) =
            fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval (boundaryValues v)) (slicePoly j F)) := by
          ext u
          have hev := slicePoly_eval j F (j.insertNth (α := fun _ => ℂ) u (boundaryValues v))
          have hrem : j.removeNth (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) = boundaryValues v := by
            ext k; simp [Fin.removeNth]
          have hins : (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) j = u :=
            Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _
          rwa [hrem, hins] at hev
        rw [this]
        exact (Polynomial.differentiable _).differentiableOn
      have hband : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          let ti := 2⁻¹ ^ (q i).1
          ti / 2 < 1 - ‖center i‖ ∧ 1 - ‖center i‖ ≤ ti := by
        intro i _
        exact (cellCenter_mem_of_active (hS (q i) (e i).2)).1
      have hinj : ∀ n₀ : ℕ, Set.InjOn (fun i : Fin N => meshLabel (2⁻¹ ^ n₀) (center i))
          ↑(Finset.univ.filter fun i : Fin N => (q i).1 = n₀) := by
        intro n₀ i₁ hi₁ i₂ hi₂ h_eq
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi₁ hi₂
        have h1eq : (2⁻¹ : ℝ) ^ n₀ = scaleWidth (q i₁).1 := by simp [scaleWidth, hi₁]
        have hc₁ : meshLabel (2⁻¹ ^ n₀) (center i₁) = (q i₁).2 := by
          rw [h1eq]
          exact (cellCenter_mem_of_active (hS (q i₁) (e i₁).2)).2
        have h2eq : (2⁻¹ : ℝ) ^ n₀ = scaleWidth (q i₂).1 := by simp [scaleWidth, hi₂]
        have hc₂ : meshLabel (2⁻¹ ^ n₀) (center i₂) = (q i₂).2 := by
          rw [h2eq]
          exact (cellCenter_mem_of_active (hS (q i₂) (e i₂).2)).2
        have hq_eq : q i₁ = q i₂ := Prod.ext (hi₁.trans hi₂.symm) (hc₁.symm.trans (h_eq.trans hc₂))
        exact e.injective (Subtype.ext hq_eq)
      have hcone : ∀ η : Circle1, ∀ i ∈ (Finset.univ : Finset (Fin N)),
          η ∈ circleArc (a i) (t i) → Metric.ball (center i) (2⁻¹ ^ (q i).1 / 8) ⊆ cone c η := by
        intro η i _ hη
        exact meshCell_ball_cone (hS (q i) (e i).2) hη
      simpa [t, scaleWidth] using hC₃ Finset.univ (fun i => (q i).1) center
        (fun i => circleArc (a i) (t i)) hband hinj hcone _ hg_diff
    calc
      ∫⁻ v : Torus d, ∫⁻ η : Circle1,
          (∑ m_idx : Fin (N * n), (circleArc (a' m_idx) (t' m_idx)).indicator
            (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth (e_tor (η, v)))) (P' m_idx)‖ₑ ^ 2)
            ((e_tor (η, v)) j)) ^ (p / 2) ∂haar1 ∂torusMeasure d
        ≤ ∫⁻ v : Torus d, C₃ * hardyPower p
            (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) ∂torusMeasure d :=
          lintegral_mono h_split
      _ = C₃ * ∫⁻ v : Torus d, hardyPower p
            (fun u => MvPolynomial.eval (j.insertNth (α := fun _ => ℂ) u (boundaryValues v)) F) ∂torusMeasure d :=
          lintegral_const_mul' _ _ hC₃_top
      _ = C₃ * polyHardy p (fun w => MvPolynomial.eval w F) := by rw [mvPoly_hardy_slice_integral hp j F]
  calc
    ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone c y.2))
          ((⋃ q₀ ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q₀.1 q₀.2}).indicator
            (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
              deriv (fun u' => Polynomial.eval u'
                (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m
      = ∫⁻ y : Torus m × Circle1,
          squareEnergy (areaMeasure.restrict (cone c y.2))
            ((⋃ i : Fin N, E y.1 i).indicator (fun z => P_cell y z (u_cell y z) * v_cell y z)) ^ (p / 2)
              ∂coneProduct m := hU_match
    _ ≤ 256 ^ (p / 2) * familyAreaPower (coneProduct m) (fun y => areaMeasure.restrict (cone c y.2)) p
          (fun y ik => (E y.1 ik.1).indicator (fun z => v_cell y z * a_cell y ik z / (t ik.1 : ℂ))) := hstep1
    _ = 256 ^ (p / 2) * familyAreaPower (coneProduct m) (fun y => areaMeasure.restrict (cone c y.2)) p
          (fun y m_idx => (E' y.1 m_idx).indicator (fun z =>
            deriv (fun w => Φ (ray y.1 w) j) z * MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (P' m_idx) /
              (t' m_idx : ℂ))) := by rw [hstep1_reindex]
    _ ≤ 256 ^ (p / 2) * (K₁ * vectorPower (Measure.map W (torusMeasure m)) p
          (fun w m_idx => polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w)) := by
          rw [← hpeak_eq]
          gcongr
    _ ≤ 256 ^ (p / 2) * (K₁ * (K₂' * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun m_idx => circleArc (a' m_idx) (t' m_idx)) (fun m_idx w => MvPolynomial.eval w (P' m_idx)) *
          (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r))) := by
          gcongr
    _ ≤ 256 ^ (p / 2) * (K₁ * (K₂' * (C₃ * polyHardy p (fun w => MvPolynomial.eval w F)) *
          (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r))) := by
          gcongr
    _ = C_tot * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
          oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r) *
          polyHardy p (fun w => MvPolynomial.eval w F) := by
          dsimp [C_tot]
          ring

lemma mesh_finset_slice_bound {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (htrace : ∀ᵐ u : Torus m ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n)))) Filter.atTop (nhds (W u)))
    (hμ : ∀ᵐ w : Fin (d + 1) → ℂ ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (j : Fin (d + 1))
    (hA1 : oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤) :
    let c : ℝ := 8 * (Real.pi + 1)
    let r : ℝ := min (1 / 2 : ℝ) (p / 2)
    let L : ℕ := Nat.ceil (2 / r) + 1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset (ℕ × ℤ × ℤ)), (∀ q ∈ S, q.2 ∈ activeMesh q.1) →
      ∀ (s₀ : ℝ), 0 < s₀ → s₀ ≤ 1 → (∀ q ∈ S, scaleWidth q.1 ≤ s₀) →
      ∀ (F : MvPolynomial (Fin (d + 1)) ℂ),
        ∫⁻ y : Torus m × Circle1,
            squareEnergy (areaMeasure.restrict (cone c y.2))
              ((⋃ q ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}).indicator
                (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                  deriv (fun u' => Polynomial.eval u'
                    (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                    (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤
          C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r) *
            polyHardy p (fun w => MvPolynomial.eval w F) := by
  obtain ⟨C, hC, H⟩ := mesh_finset_slice_bound_uniform (d := d) hp
  exact ⟨C, hC, H hd hΦ hσ htrace hμ j hA1⟩

private lemma iSup_rpow_le {α : Type*} [Nonempty α] (f : α → ℝ≥0∞) {q : ℝ} (hq : 0 < q)
    {B : ℝ≥0∞} (hf : ∀ a, f a ^ q ≤ B) : (⨆ a, f a) ^ q ≤ B := by
  by_cases hB : B = ⊤
  · simp [hB]
  · have hf_le : ∀ a, f a ≤ B ^ (1 / q) := by
      intro a
      have hpow := ENNReal.rpow_le_rpow (hf a) (show (0 : ℝ) ≤ 1 / q by positivity)
      have hqinv : q * (1 / q) = 1 := by field_simp [hq.ne']
      rwa [← ENNReal.rpow_mul, hqinv, ENNReal.rpow_one] at hpow
    have hsup : (⨆ a, f a) ≤ B ^ (1 / q) := iSup_le hf_le
    have hpow2 := ENNReal.rpow_le_rpow hsup hq.le
    have hqinv2 : (1 / q) * q = 1 := by field_simp [hq.ne']
    rwa [← ENNReal.rpow_mul, hqinv2, ENNReal.rpow_one] at hpow2

lemma mesh_countable_slice_bound_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    let c : ℝ := 8 * (Real.pi + 1)
    let r : ℝ := min (1 / 2 : ℝ) (p / 2)
    let L : ℕ := Nat.ceil (2 / r) + 1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
        DifferentiableOn ℂ Φ (polydisc m) → Set.MapsTo Φ (polydisc m) (polydisc (d + 1)) →
        ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ},
          Filter.Tendsto σ Filter.atTop Filter.atTop →
          (∀ᵐ u ∂torusMeasure m, Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n))))
            Filter.atTop (nhds (W u))) →
          (∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1)) →
          ∀ j : Fin (d + 1),
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤ →
            ∀ (n₀ : ℕ) (F : MvPolynomial (Fin (d + 1)) ℂ),
            ∫⁻ y : Torus m × Circle1,
                squareEnergy (areaMeasure.restrict (cone c y.2))
                  (({z ∈ unitDisc | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}).indicator
                    (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                      deriv (fun u' => Polynomial.eval u'
                        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                        (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤
              C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
                oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * scaleWidth n₀) 1) j ^ (r / p)) ^ (p / r) *
                polyHardy p (fun w => MvPolynomial.eval w F) := by
  intro c r L
  obtain ⟨C, hC_top, hC_uniform⟩ := mesh_finset_slice_bound_uniform (d := d) hp
  refine ⟨C, hC_top, ?_⟩
  intro m Φ hd hΦ W σ hσ htrace hμ j hA1 n₀ F
  have hC := hC_uniform hd hΦ hσ htrace hμ j hA1
  let S_tail : ℕ → Finset (ℕ × ℤ × ℤ) := fun M =>
    (Finset.Ico n₀ M).biUnion (fun l => (activeMesh l).image (fun ab => (l, ab)))
  have hS_sub : ∀ M, ∀ q ∈ S_tail M, q.2 ∈ activeMesh q.1 := by
    intro M q hq
    rcases Finset.mem_biUnion.mp hq with ⟨l, _, hql⟩
    rcases Finset.mem_image.mp hql with ⟨ab, hab, rfl⟩
    exact hab
  have hS_scale : ∀ M, ∀ q ∈ S_tail M, scaleWidth q.1 ≤ scaleWidth n₀ := by
    intro M q hq
    rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
    rcases Finset.mem_image.mp hql with ⟨ab, _, rfl⟩
    have hnl : n₀ ≤ l := (Finset.mem_Ico.mp hl).1
    dsimp [scaleWidth]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnl
  have hS_mono : ∀ ⦃M₁ M₂ : ℕ⦄, M₁ ≤ M₂ → S_tail M₁ ⊆ S_tail M₂ := by
    intro M₁ M₂ hM
    exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.Ico_subset_Ico_right hM)
  let E_inf : Torus m → Set ℂ := fun u =>
    {z ∈ unitDisc | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, Φ (ray u z) j ∈ meshCell l ab}
  let E_M : ℕ → Torus m → Set ℂ := fun M u =>
    ⋃ q ∈ S_tail M, {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q.1 q.2}
  have hE_union : ∀ u, E_inf u = ⋃ M : ℕ, E_M M u := by
    intro u
    ext z
    simp only [E_inf, E_M, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hz, l, hl, ab, hab, hcell⟩
      refine ⟨l + 1, (l, ab), Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨hl, Nat.lt_succ_self l⟩,
        Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩, hz, hcell⟩
    · rintro ⟨M, q, hq, hz, hcell⟩
      rcases Finset.mem_biUnion.mp hq with ⟨l, hl, hql⟩
      rcases Finset.mem_image.mp hql with ⟨ab, hab, rfl⟩
      exact ⟨hz, l, (Finset.mem_Ico.mp hl).1, ab, hab, hcell⟩
  have hE_mono : ∀ u, Monotone (fun M => E_M M u) := by
    intro u M₁ M₂ hM z hz
    simp only [E_M, Set.mem_iUnion, Set.mem_setOf_eq] at hz ⊢
    rcases hz with ⟨q, hq, hdz⟩
    exact ⟨q, hS_mono hM hq, hdz⟩
  let g_int : Torus m × Circle1 → ℂ → ℝ≥0∞ := fun y z =>
    ‖deriv (fun w => Φ (ray y.1 w) j) z *
      deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
        (Φ (ray y.1 z) j)‖ₑ ^ 2
  have h_ud_open : IsOpen unitDisc := isOpen_lt continuous_norm continuous_const
  have h_g_meas : ∀ y : Torus m × Circle1, AEMeasurable (g_int y) (areaMeasure.restrict (cone c y.2)) := by
    intro y
    have hd_ray : Differentiable ℂ (ray y.1) :=
      differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
    have hcomp := hd.comp hd_ray.differentiableOn (ray_maps y.1)
    have hproj : Differentiable ℂ (fun x : Fin (d + 1) → ℂ => x j) :=
      differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j
    have hd_j : DifferentiableOn ℂ (fun w => Φ (ray y.1 w) j) unitDisc := by
      simpa only [Function.comp_def] using hproj.comp_differentiableOn hcomp
    have hv_cont : ContinuousOn (fun z => deriv (fun w => Φ (ray y.1 w) j) z) unitDisc :=
      (hd_j.analyticOnNhd h_ud_open).deriv.continuousOn
    have hp_cont : ContinuousOn (fun z => deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) (Φ (ray y.1 z) j)) unitDisc := by
      have h_poly_fn : ∀ z, deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) (Φ (ray y.1 z) j) =
          Polynomial.eval (Φ (ray y.1 z) j)
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (Polynomial.derivative (slicePoly j F))) := by
        intro z
        rw [Polynomial.deriv, Polynomial.derivative_map]
      simp_rw [h_poly_fn]
      have h_cont_sum : ContinuousOn (fun z => ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
          MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) ((Polynomial.derivative (slicePoly j F)).coeff k) *
            (Φ (ray y.1 z) j) ^ k) unitDisc := by
        have hrem_cont : Continuous (j.removeNth (α := fun _ => ℂ)) :=
          continuous_pi (fun k => continuous_apply (j.succAbove k))
        induction (Polynomial.derivative (slicePoly j F)).support using Finset.induction with
        | empty => simpa using continuousOn_const
        | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) ih
          · exact (mvPoly_eval_continuous _).continuousOn.comp
              (hrem_cont.continuousOn.comp hcomp.continuousOn (fun _ _ => Set.mem_univ _)) (fun _ _ => Set.mem_univ _)
          · exact ((continuous_apply j).continuousOn.comp hcomp.continuousOn (fun _ _ => Set.mem_univ _)).pow k
      refine h_cont_sum.congr (fun z _ => ?_)
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      rfl
    have hprod_cont : ContinuousOn (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)) unitDisc := hv_cont.mul hp_cont
    have h_aem_u : AEMeasurable (g_int y) (areaMeasure.restrict unitDisc) :=
      (((hprod_cont.aestronglyMeasurable h_ud_open.measurableSet).aemeasurable).eNorm).pow_const 2
    exact h_aem_u.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ cone c y.2) => hz.1) le_rfl)
  have hE_M_meas : ∀ M u, MeasurableSet (E_M M u) := by
    intro M u
    refine Finset.measurableSet_biUnion _ (fun q₀ _ => ?_)
    have hd_ray : Differentiable ℂ (ray u) := differentiable_pi.mpr (fun k => differentiable_id.mul_const _)
    have hΦ_ray : ContinuousOn (fun z => Φ (ray u z) j) unitDisc :=
      (continuous_apply j).continuousOn.comp (hd.comp hd_ray.differentiableOn (ray_maps u)).continuousOn
        (fun _ _ => Set.mem_univ _)
    have hcont_res : Continuous (unitDisc.domRestrict fun z => Φ (ray u z) j) :=
      continuousOn_iff_continuous_domRestrict.mp hΦ_ray
    have hmeas_res := (measurableSet_meshCell q₀.1 q₀.2).preimage hcont_res.measurable
    have hemb : MeasurableEmbedding (Subtype.val : unitDisc → ℂ) :=
      MeasurableEmbedding.subtype_coe h_ud_open.measurableSet
    have hEeq : {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q₀.1 q₀.2} =
        Subtype.val '' ((unitDisc.domRestrict fun z => Φ (ray u z) j) ⁻¹' meshCell q₀.1 q₀.2) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists, Set.domRestrict_apply]
      constructor
      · intro ⟨hz1, hz2⟩; exact ⟨z, hz1, hz2, rfl⟩
      · rintro ⟨w, hw1, hw2, rfl⟩; exact ⟨hw1, hw2⟩
    rw [hEeq]
    exact hemb.measurableSet_image.mpr hmeas_res
  let F_M : ℕ → Torus m × Circle1 → ℝ≥0∞ := fun M y =>
    squareEnergy (areaMeasure.restrict (cone c y.2))
      ((E_M M y.1).indicator (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j))) ^ (p / 2)
  let F_inf : Torus m × Circle1 → ℝ≥0∞ := fun y =>
    squareEnergy (areaMeasure.restrict (cone c y.2))
      ((E_inf y.1).indicator (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j))) ^ (p / 2)
  have hB_bound : ∀ M : ℕ, ∫⁻ y : Torus m × Circle1, F_M M y ∂coneProduct m ≤
      C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
        oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * scaleWidth n₀) 1) j ^ (r / p)) ^ (p / r) *
        polyHardy p (fun w => MvPolynomial.eval w F) :=
    fun M => hC (S_tail M) (hS_sub M) (scaleWidth n₀) (scaleWidth_pos _) (scaleWidth_le_one _) (hS_scale M) F
  have hF_ind_eq : ∀ (s : Set ℂ) (y : Torus m × Circle1),
      squareEnergy (areaMeasure.restrict (cone c y.2)) (s.indicator (fun z =>
        deriv (fun w => Φ (ray y.1 w) j) z *
          deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
            (Φ (ray y.1 z) j))) =
      ∫⁻ z in cone c y.2, s.indicator (g_int y) z ∂areaMeasure := by
    intro s y
    unfold squareEnergy
    refine lintegral_congr (fun z => ?_)
    by_cases hz : z ∈ s <;> simp [Set.indicator, hz, g_int]
  have h_pt_iSup : ∀ y : Torus m × Circle1, F_inf y ≤ ⨆ M : ℕ, F_M M y := by
    intro y
    have h_sq_eq : ∫⁻ z in cone c y.2, (E_inf y.1).indicator (g_int y) z ∂areaMeasure =
        ⨆ M : ℕ, ∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure := by
      have h_ind_sup : (E_inf y.1).indicator (g_int y) = ⨆ M : ℕ, (E_M M y.1).indicator (g_int y) := by
        ext z
        rw [iSup_apply]
        by_cases hz : z ∈ E_inf y.1
        · rw [Set.indicator_of_mem hz]
          rw [hE_union, Set.mem_iUnion] at hz
          rcases hz with ⟨M₀, hM₀⟩
          refine le_antisymm (le_iSup_of_le M₀ (by rw [Set.indicator_of_mem hM₀])) (iSup_le fun M => ?_)
          by_cases hM : z ∈ E_M M y.1 <;> simp [Set.indicator, hM]
        · rw [Set.indicator_of_notMem hz]
          have hnot_all : ∀ M : ℕ, (E_M M y.1).indicator (g_int y) z = 0 := fun M =>
            Set.indicator_of_notMem (f := g_int y) (fun hM => hz (hE_union y.1 ▸ Set.mem_iUnion.mpr ⟨M, hM⟩))
          simp_rw [hnot_all]
          simp
      rw [h_ind_sup]
      simp_rw [iSup_apply]
      exact lintegral_iSup' (fun M => (h_g_meas y).indicator (hE_M_meas M y.1))
        (ae_of_all _ fun z M₁ M₂ hM => by
          dsimp only
          by_cases h1 : z ∈ E_M M₁ y.1
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hE_mono y.1 hM h1)]
          · rw [Set.indicator_of_notMem h1]; exact bot_le)
    have h_lhs : F_inf y = (∫⁻ z in cone c y.2, (E_inf y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2) := by
      dsimp [F_inf]
      rw [hF_ind_eq]
    have h_rhs : ∀ M : ℕ, F_M M y = (∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2) :=
      fun M => by dsimp [F_M]; rw [hF_ind_eq]
    rw [h_lhs]
    simp_rw [h_rhs, h_sq_eq]
    exact iSup_rpow_le _ (half_pos hp) (fun M => le_iSup (fun M =>
      (∫⁻ z in cone c y.2, (E_M M y.1).indicator (g_int y) z ∂areaMeasure) ^ (p / 2)) M)
  have hF_meas : ∀ M : ℕ, Measurable (F_M M) := by
    intro M
    classical
    let X := (Torus m × Circle1) × ℂ
    let S_cone : Set X := {a | a.2 ∈ cone c a.1.2}
    have ht_cont : Continuous (fun a : X => boundaryPoint a.1.2) :=
      continuous_boundaryPoint.comp (continuous_snd.comp continuous_fst)
    have hS_cone : MeasurableSet S_cone :=
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt (continuous_snd.sub ht_cont).norm
          (continuous_const.mul (continuous_const.sub continuous_snd.norm)))).measurableSet
    have hr_joint : Continuous (fun a : X => ray a.1.1 a.2) :=
      ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have hX_open : IsOpen {a : X | a.2 ∈ unitDisc} :=
      isOpen_lt continuous_snd.norm continuous_const
    let Φ_ext : X → Fin (d + 1) → ℂ := fun a =>
      if a.2 ∈ unitDisc then Φ (ray a.1.1 a.2) else 0
    have hΦ_ext_meas : Measurable Φ_ext := by
      have hcont_on : ContinuousOn (fun a : X => Φ (ray a.1.1 a.2)) {a : X | a.2 ∈ unitDisc} :=
        hd.continuousOn.comp hr_joint.continuousOn (fun a (ha : a.2 ∈ unitDisc) => ray_maps a.1.1 ha)
      have hcont_res : Continuous ({a : X | a.2 ∈ unitDisc}.domRestrict fun a => Φ (ray a.1.1 a.2)) :=
        continuousOn_iff_continuous_domRestrict.mp hcont_on
      have hemb : MeasurableEmbedding (Subtype.val : {a : X | a.2 ∈ unitDisc} → X) :=
        MeasurableEmbedding.subtype_coe hX_open.measurableSet
      intro s hs
      have h1 : MeasurableSet (Subtype.val ''
          (({a : X | a.2 ∈ unitDisc}.domRestrict fun a => Φ (ray a.1.1 a.2)) ⁻¹' s)) :=
        hemb.measurableSet_image.mpr (hs.preimage hcont_res.measurable)
      by_cases h0 : (0 : Fin (d + 1) → ℂ) ∈ s
      · have hpre : Φ_ext ⁻¹' s = (Subtype.val ''
            (({a : X | a.2 ∈ unitDisc}.domRestrict fun a => Φ (ray a.1.1 a.2)) ⁻¹' s)) ∪
            {a : X | a.2 ∈ unitDisc}ᶜ := by
          ext a
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, Set.domRestrict_apply,
            Set.mem_compl_iff, Set.mem_ofPred_eq, Φ_ext]
          by_cases ha : a.2 ∈ unitDisc
          · simp [ha]
          · simp [ha, h0]
        rw [hpre]
        exact h1.union hX_open.measurableSet.compl
      · have hpre : Φ_ext ⁻¹' s = Subtype.val ''
            (({a : X | a.2 ∈ unitDisc}.domRestrict fun a => Φ (ray a.1.1 a.2)) ⁻¹' s) := by
          ext a
          simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.domRestrict_apply,
            Set.mem_ofPred_eq, Φ_ext]
          by_cases ha : a.2 ∈ unitDisc
          · simp [ha]
          · simp [ha, h0]
        rw [hpre]
        exact h1
    have hS_EM : MeasurableSet {a : X | a.2 ∈ E_M M a.1.1} := by
      have h_eq_set : {a : X | a.2 ∈ E_M M a.1.1} =
          {a : X | a.2 ∈ unitDisc} ∩ ⋃ q ∈ S_tail M, {a : X | Φ_ext a j ∈ meshCell q.1 q.2} := by
        ext a
        simp only [E_M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Φ_ext]
        constructor
        · rintro ⟨q, hq, ha_disc, ha_cell⟩
          refine ⟨ha_disc, q, hq, ?_⟩
          simpa [ha_disc] using ha_cell
        · rintro ⟨ha_disc, q, hq, ha_cell⟩
          refine ⟨q, hq, ha_disc, ?_⟩
          simpa [ha_disc] using ha_cell
      rw [h_eq_set]
      refine hX_open.measurableSet.inter (Finset.measurableSet_biUnion _ fun q _ => ?_)
      exact (measurableSet_meshCell q.1 q.2).preimage ((measurable_pi_apply j).comp hΦ_ext_meas)
    have hd_Φj : Measurable (fun a : X => fderiv ℂ (fun x => Φ x j) (ray a.1.1 a.2) (ray a.1.1 1)) := by
      have hxy : Measurable (fun a : X => ray a.1.1 1) :=
        (ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).measurable
      have hEval : Continuous (fun q : ((Fin m → ℂ) →L[ℂ] ℂ) × (Fin m → ℂ) => q.1 q.2) :=
        isBoundedBilinearMap_apply.continuous
      exact hEval.measurable.comp (((measurable_fderiv ℂ (fun x => Φ x j)).comp hr_joint.measurable).prodMk hxy)
    have hp_joint : Measurable (fun a : X => deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j)) := by
      have h_poly_fn : ∀ a : X, deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j) =
          Polynomial.eval (Φ_ext a j)
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (Polynomial.derivative (slicePoly j F))) := by
        intro a
        rw [Polynomial.deriv, Polynomial.derivative_map]
      simp_rw [h_poly_fn]
      have h_sum_eq : ∀ a : X, Polynomial.eval (Φ_ext a j)
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (Polynomial.derivative (slicePoly j F))) =
          ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
            MvPolynomial.eval (j.removeNth (Φ_ext a)) ((Polynomial.derivative (slicePoly j F)).coeff k) *
              (Φ_ext a j) ^ k := by
        intro a
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
        rfl
      simp_rw [h_sum_eq]
      refine Finset.measurable_sum _ (fun k _ => Measurable.mul ?_ ?_)
      · have h_rem : Measurable (fun a : X => j.removeNth (Φ_ext a)) :=
          measurable_pi_iff.mpr (fun i => (measurable_pi_apply (j.succAbove i)).comp hΦ_ext_meas)
        exact (mvPoly_eval_continuous _).measurable.comp h_rem
      · exact ((measurable_pi_apply j).comp hΦ_ext_meas).pow_const k
    let H_joint : X → ℝ≥0∞ := (S_cone ∩ {a : X | a.2 ∈ E_M M a.1.1}).indicator
      (fun a => ‖fderiv ℂ (fun x => Φ x j) (ray a.1.1 a.2) (ray a.1.1 1) *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j)‖ₑ ^ 2)
    have hH_meas : Measurable H_joint :=
      (((hd_Φj.mul hp_joint).eNorm).pow_const 2).indicator (hS_cone.inter hS_EM)
    have h_eq_int : ∀ y : Torus m × Circle1, F_M M y = (∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure) ^ (p / 2) := by
      intro y
      dsimp [F_M]
      rw [hF_ind_eq]
      congr 1
      rw [← lintegral_indicator (cone_measurable c y.2)]
      refine lintegral_congr (fun z => ?_)
      by_cases hzc : z ∈ cone c y.2
      · by_cases hze : z ∈ E_M M y.1
        · have hz_disc : z ∈ unitDisc := hzc.1
          have h_Φ_diff : DifferentiableOn ℂ (fun x => Φ x j) (polydisc m) := by
            have hproj : Differentiable ℂ (fun x : Fin (d + 1) → ℂ => x j) :=
              differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j
            simpa only [Function.comp_def] using hproj.comp_differentiableOn hd
          have h_der : deriv (fun w => Φ (ray y.1 w) j) z =
              fderiv ℂ (fun x => Φ x j) (ray y.1 z) (ray y.1 1) :=
            slice_deriv_eq h_Φ_diff y.1 hz_disc
          have hΦ_eq : Φ_ext (y, z) = Φ (ray y.1 z) := by simp [Φ_ext, hz_disc]
          have h_mem : (y, z) ∈ S_cone ∩ {a : X | a.2 ∈ E_M M a.1.1} := ⟨hzc, hze⟩
          rw [Set.indicator_of_mem hzc, Set.indicator_of_mem hze]
          dsimp only [H_joint]
          rw [Set.indicator_of_mem h_mem]
          dsimp only [g_int]
          rw [h_der, hΦ_eq]
        · have h_not : (y, z) ∉ S_cone ∩ {a : X | a.2 ∈ E_M M a.1.1} := fun h => hze h.2
          rw [Set.indicator_of_mem hzc, Set.indicator_of_notMem hze]
          dsimp only [H_joint]
          rw [Set.indicator_of_notMem h_not]
      · have h_not : (y, z) ∉ S_cone ∩ {a : X | a.2 ∈ E_M M a.1.1} := fun h => hzc h.1
        rw [Set.indicator_of_notMem hzc]
        dsimp only [H_joint]
        rw [Set.indicator_of_notMem h_not]
    have : SFinite areaMeasure := by unfold areaMeasure; infer_instance
    have h_meas_int : Measurable (fun y : Torus m × Circle1 => ∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure) :=
      (show Measurable (Function.uncurry (fun y z => H_joint (y, z))) from hH_meas).lintegral_prod_right
    have h_meas_F : Measurable (F_M M) := by
      have : F_M M = fun y => (∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure) ^ (p / 2) := funext h_eq_int
      rw [this]
      exact h_meas_int.pow_const (p / 2)
    exact h_meas_F
  calc
    ∫⁻ y : Torus m × Circle1, F_inf y ∂coneProduct m
      ≤ ∫⁻ y : Torus m × Circle1, ⨆ M : ℕ, F_M M y ∂coneProduct m := lintegral_mono h_pt_iSup
    _ = ⨆ M : ℕ, ∫⁻ y : Torus m × Circle1, F_M M y ∂coneProduct m :=
        lintegral_iSup hF_meas (fun M₁ M₂ hM y => by
          dsimp [F_M]
          rw [hF_ind_eq, hF_ind_eq]
          refine ENNReal.rpow_le_rpow (lintegral_mono fun z => ?_) (by positivity)
          by_cases h1 : z ∈ E_M M₁ y.1
          · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hE_mono y.1 hM h1)]
          · rw [Set.indicator_of_notMem h1]; exact bot_le)
    _ ≤ C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
          oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * scaleWidth n₀) 1) j ^ (r / p)) ^ (p / r) *
          polyHardy p (fun w => MvPolynomial.eval w F) := iSup_le hB_bound

lemma mesh_countable_slice_bound {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (htrace : ∀ᵐ u : Torus m ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n)))) Filter.atTop (nhds (W u)))
    (hμ : ∀ᵐ w : Fin (d + 1) → ℂ ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (j : Fin (d + 1))
    (hA1 : oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤) :
    let c : ℝ := 8 * (Real.pi + 1)
    let r : ℝ := min (1 / 2 : ℝ) (p / 2)
    let L : ℕ := Nat.ceil (2 / r) + 1
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (n₀ : ℕ) (F : MvPolynomial (Fin (d + 1)) ℂ),
      ∫⁻ y : Torus m × Circle1,
          squareEnergy (areaMeasure.restrict (cone c y.2))
            (({z ∈ unitDisc | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}).indicator
              (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                deriv (fun u' => Polynomial.eval u'
                  (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                  (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤
        C * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
          oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * scaleWidth n₀) 1) j ^ (r / p)) ^ (p / r) *
          polyHardy p (fun w => MvPolynomial.eval w F) := by
  obtain ⟨C, hC, H⟩ := mesh_countable_slice_bound_uniform (d := d) hp
  exact ⟨C, hC, H hd hΦ hσ htrace hμ j hA1⟩

private lemma isOpen_unitDisc : IsOpen unitDisc :=
  isOpen_lt continuous_norm continuous_const

open Classical in
private lemma measurable_ite_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {S : Set α} (hS : IsOpen S) {f : α → β} (hf : ContinuousOn f S) :
    Measurable (fun a => if a ∈ S then f a else 0) := by
  have hcont_res : Continuous (S.domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
  have hemb : MeasurableEmbedding (Subtype.val : S → α) := MeasurableEmbedding.subtype_coe hS.measurableSet
  intro s hs
  have h1 : MeasurableSet (Subtype.val '' ((S.domRestrict f) ⁻¹' s)) :=
    hemb.measurableSet_image.mpr (hs.preimage hcont_res.measurable)
  by_cases h0 : (0 : β) ∈ s
  · have hpre : (fun a => if a ∈ S then f a else 0) ⁻¹' s =
        (Subtype.val '' ((S.domRestrict f) ⁻¹' s)) ∪ Sᶜ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, Set.domRestrict_apply,
        Set.mem_compl_iff]
      by_cases ha : a ∈ S
      · simp [ha]
      · simp [ha, h0]
    rw [hpre]; exact h1.union hS.measurableSet.compl
  · have hpre : (fun a => if a ∈ S then f a else 0) ⁻¹' s =
        Subtype.val '' ((S.domRestrict f) ⁻¹' s) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_image, Subtype.exists, Set.domRestrict_apply]
      by_cases ha : a ∈ S
      · simp [ha]
      · simp [ha, h0]
    rw [hpre]; exact h1

private lemma fin_sum_rpow_le {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 ≤ q) (f : Fin n → ℝ≥0∞) :
    (∑ i : Fin n, f i) ^ q ≤ (n : ℝ≥0∞) ^ q * ∑ i : Fin n, f i ^ q := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h_le : ∑ i : Fin n, f i ≤ (n : ℝ≥0∞) * f i₀ := by
    calc ∑ i : Fin n, f i ≤ ∑ _i : Fin n, f i₀ := Finset.sum_le_sum (fun i _ => hi₀ i (Finset.mem_univ i))
      _ = (n : ℝ≥0∞) * f i₀ := by simp
  have hi₀_sum : f i₀ ^ q ≤ ∑ i : Fin n, f i ^ q :=
    Finset.single_le_sum (f := fun i => f i ^ q) (fun _ _ => bot_le) (Finset.mem_univ i₀)
  calc (∑ i : Fin n, f i) ^ q
      ≤ ((n : ℝ≥0∞) * f i₀) ^ q := ENNReal.rpow_le_rpow h_le hq
    _ = (n : ℝ≥0∞) ^ q * f i₀ ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq
    _ ≤ (n : ℝ≥0∞) ^ q * ∑ i : Fin n, f i ^ q := by gcongr

lemma poisson_origin_bound {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ} (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
      ‖MvPolynomial.eval (Φ 0) F‖ₑ ^ p ≤ C * polyHardy p (fun w => MvPolynomial.eval w F) := by
  have h0m : (0 : Fin m → ℂ) ∈ polydisc m := fun k => by simp
  have hΦ0 : Φ 0 ∈ polydisc (d + 1) := hΦ h0m
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin (d + 1) => ‖Φ 0 j‖) Finset.univ_nonempty
  let ρ₀ : ℝ := ‖Φ 0 j₀‖
  have hρ0 : 0 ≤ ρ₀ := norm_nonneg _
  have hρ1 : ρ₀ < 1 := hΦ0 j₀
  refine ⟨ENNReal.ofReal (((3 + ρ₀) / (1 - ρ₀)) ^ (2 * (d + 1))), ENNReal.ofReal_ne_top, fun F => ?_⟩
  exact polydisc_point_eval hp hρ0 hρ1 (mvPoly_eval_differentiable F).differentiableOn
    (fun j => hj₀ j (Finset.mem_univ j))

lemma boundedness_of_A1_area_uniform {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ C D : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧
      ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
        DifferentiableOn ℂ Φ (polydisc m) → Set.MapsTo Φ (polydisc m) (polydisc (d + 1)) →
        ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ},
          Filter.Tendsto σ Filter.atTop Filter.atTop →
          (∀ᵐ u ∂torusMeasure m, Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n))))
            Filter.atTop (nhds (W u))) →
          (∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1)) →
          oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 ≠ ⊤ →
          ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
            polyHardy p (fun z => MvPolynomial.eval (Φ z) F) ≤
              C * (‖MvPolynomial.eval (Φ 0) F‖ₑ ^ p + D * oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 *
                polyHardy p (fun w => MvPolynomial.eval w F)) := by
  let c : ℝ := 8 * (Real.pi + 1)
  have hc : 7 ≤ c := by dsimp [c]; linarith [Real.pi_pos]
  obtain ⟨C_area, hC_area_top, hC_area⟩ := eq_area hp hc

  let r : ℝ := min (1 / 2) (p / 2)
  let L : ℕ := ⌈2 / r⌉₊ + 1
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hLr : 1 < (L : ℝ) * r := by
    have h1 : 2 / r ≤ (⌈2 / r⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 / r + 1 ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
    have h3 : (2 / r + 1) * r ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_right h2 hr.le
    have h2r : (2 / r + 1) * r = 2 + r := by field_simp [hr.ne']
    linarith
  let q_geo : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(↑L * r - 1)))
  have hq_lt : q_geo < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeo_top : (∑' k : ℕ, q_geo ^ k) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric q_geo]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq_lt).ne'
  obtain ⟨M, hM, hmesh⟩ := mesh_countable_slice_bound_uniform (d := d) hp
  let B := (∑' k : ℕ, q_geo ^ k) ^ (p / r)
  let T := ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2)
  have hT : T ≠ ⊤ := by
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  let D := T * (∑ _j : Fin (d + 1), M * B)
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top hT (ENNReal.sum_ne_top.mpr
    (fun _ _ => ENNReal.mul_ne_top hM (ENNReal.rpow_ne_top_of_nonneg (by positivity) hgeo_top)))
  refine ⟨C_area, D, hC_area_top, hD, ?_⟩
  intro m Φ hd hΦ W σ hσ htrace hμ hA1 F
  let A := oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1
  have hAj (j : Fin (d + 1)) :
      oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≤ A :=
    le_iSup (oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1) j
  let C_slice := fun _ : Fin (d + 1) => M
  have hC_slice := fun j => hmesh hd hΦ hσ htrace hμ j (ne_top_of_le_ne_top hA1 (hAj j))
  let A_geom : Fin (d + 1) → ℝ≥0∞ := fun j =>
    (oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ^ (r / p) *
      (∑' k : ℕ, q_geo ^ k)) ^ (p / r)
  let C_slice_sum : ℝ≥0∞ := ∑ j : Fin (d + 1), C_slice j * A_geom j
  have hsum : T * C_slice_sum ≤ D * A := by
    unfold D C_slice_sum
    rw [mul_assoc T, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ zero_le
    refine Finset.sum_le_sum fun j _ => ?_
    change M * A_geom j ≤ M * B * A
    unfold A_geom
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show r / p * (p / r) = 1 by field_simp, ENNReal.rpow_one, mul_right_comm M B A,
      mul_assoc M A B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hAj j) zero_le) zero_le
  let G : (Fin m → ℂ) → ℂ := fun z => MvPolynomial.eval (Φ z) F
  have hdG : DifferentiableOn ℂ G (polydisc m) := (mvPoly_eval_differentiable F).comp_differentiableOn hd
  have h_area := (hC_area m G hdG).1
  have h_sliced : slicedArea p c G ≤ ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) *
      (d + 1 : ℝ≥0∞) ^ (p / 2) * C_slice_sum * polyHardy p (fun w => MvPolynomial.eval w F) := by
    have h_meas_ce : Measurable (fun y : Torus m × Circle1 =>
        (coneEnergyAt c y.1 y.2 G) ^ (p / 2)) :=
      (cone_energy_measurable hdG c).pow_const (p / 2)
    have h_eq_prod : slicedArea p c G = ∫⁻ y : Torus m × Circle1,
        (coneEnergyAt c y.1 y.2 G) ^ (p / 2) ∂coneProduct m := by
      unfold slicedArea areaPower coneProduct
      have : SFinite haar1 := inferInstance
      rw [lintegral_prod _ h_meas_ce.aemeasurable]
      rfl
    let term : Fin (d + 1) → Torus m × Circle1 → ℂ → ℂ := fun j y z =>
      deriv (fun w => Φ (ray y.1 w) j) z *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)
    have h_ce_le : ∀ y : Torus m × Circle1,
        coneEnergyAt c y.1 y.2 G ≤ (d + 1 : ℝ≥0∞) ^ (2 : ℝ) *
          ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) := by
      intro y
      have h_pt : ∀ z ∈ cone c y.2,
          ‖deriv (slice G y.1) z‖ₑ ^ 2 ≤
            (d + 1 : ℝ≥0∞) ^ (2 : ℝ) * ∑ j : Fin (d + 1), ‖term j y z‖ₑ ^ 2 := by
        intro z hz
        have hder : deriv (slice G y.1) z = ∑ j : Fin (d + 1), term j y z :=
          mvPoly_comp_slice_deriv hd y.1 hz.1 F
        rw [hder]
        calc ‖∑ j : Fin (d + 1), term j y z‖ₑ ^ 2
            ≤ (∑ j : Fin (d + 1), ‖term j y z‖ₑ) ^ 2 := pow_le_pow_left' (eNorm_sum_le _ _) 2
          _ = (∑ j : Fin (d + 1), ‖term j y z‖ₑ) ^ (2 : ℝ) := (ENNReal.rpow_natCast _ 2).symm
          _ ≤ ((d + 1 : ℕ) : ℝ≥0∞) ^ (2 : ℝ) * ∑ j : Fin (d + 1), ‖term j y z‖ₑ ^ (2 : ℝ) :=
              fin_sum_rpow_le (n := d + 1) (by norm_num) (fun j => ‖term j y z‖ₑ)
          _ = (d + 1 : ℝ≥0∞) ^ (2 : ℝ) * ∑ j : Fin (d + 1), ‖term j y z‖ₑ ^ 2 := by
              congr 1
              · push_cast; rfl
              · refine Finset.sum_congr rfl (fun j _ => ENNReal.rpow_natCast _ 2)
      have h_meas_term : ∀ j : Fin (d + 1),
          AEMeasurable (fun z => ‖term j y z‖ₑ ^ 2) (areaMeasure.restrict (cone c y.2)) := by
        intro j
        have hcomp : ContinuousOn (fun z => Φ (ray y.1 z)) unitDisc :=
          hd.continuousOn.comp (ray_joint.comp (continuous_const.prodMk continuous_id)).continuousOn
            (fun z hz => ray_maps y.1 (show z ∈ unitDisc from hz))
        have h_ud_open : IsOpen unitDisc := isOpen_unitDisc
        have hd_j : DifferentiableOn ℂ (fun w => Φ (ray y.1 w) j) unitDisc :=
          slice_diff ((differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j).comp_differentiableOn hd) y.1
        have hv_cont : ContinuousOn (fun w => deriv (fun x => Φ (ray y.1 x) j) w) unitDisc :=
          (hd_j.analyticOnNhd h_ud_open).deriv.continuousOn
        have hp_cont : ContinuousOn (fun z => deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
            (Φ (ray y.1 z) j)) unitDisc := by
          have h_poly_fn : ∀ z, deriv (fun u' => Polynomial.eval u'
              (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
              (Φ (ray y.1 z) j) =
              Polynomial.eval (Φ (ray y.1 z) j)
                (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))))
                  (Polynomial.derivative (slicePoly j F))) := by
            intro z; rw [Polynomial.deriv, Polynomial.derivative_map]
          simp_rw [h_poly_fn]
          have hrem_cont : Continuous (j.removeNth (α := fun _ => ℂ)) :=
            continuous_pi (fun k => continuous_apply (j.succAbove k))
          have h_cont_sum : ContinuousOn (fun z => ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
              MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) ((Polynomial.derivative (slicePoly j F)).coeff k) *
                (Φ (ray y.1 z) j) ^ k) unitDisc := by
            induction (Polynomial.derivative (slicePoly j F)).support using Finset.induction with
            | empty => simpa using continuousOn_const
            | insert k s hk ih =>
              simp only [Finset.sum_insert hk]
              refine ContinuousOn.add (ContinuousOn.mul ?_ ?_) ih
              · exact (mvPoly_eval_continuous _).continuousOn.comp
                  (hrem_cont.continuousOn.comp hcomp (fun _ _ => Set.mem_univ _)) (fun _ _ => Set.mem_univ _)
              · exact ((continuous_apply j).continuousOn.comp hcomp (fun _ _ => Set.mem_univ _)).pow k
          refine h_cont_sum.congr (fun z _ => ?_)
          rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]; rfl
        have h_aem_u : AEMeasurable (fun z => ‖term j y z‖ₑ ^ 2) (areaMeasure.restrict unitDisc) :=
          (((hv_cont.mul hp_cont).aestronglyMeasurable h_ud_open.measurableSet).aemeasurable).eNorm.pow_const 2
        exact h_aem_u.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ cone c y.2) => hz.1) le_rfl)
      calc coneEnergyAt c y.1 y.2 G
          = ∫⁻ z in cone c y.2, ‖deriv (slice G y.1) z‖ₑ ^ 2 ∂areaMeasure := rfl
        _ ≤ ∫⁻ z in cone c y.2, (d + 1 : ℝ≥0∞) ^ (2 : ℝ) * ∑ j : Fin (d + 1), ‖term j y z‖ₑ ^ 2 ∂areaMeasure :=
            setLIntegral_mono' (cone_measurable c y.2) h_pt
        _ = (d + 1 : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ z in cone c y.2, ∑ j : Fin (d + 1), ‖term j y z‖ₑ ^ 2 ∂areaMeasure :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
        _ = (d + 1 : ℝ≥0∞) ^ (2 : ℝ) * ∑ j : Fin (d + 1),
              squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) := by
            congr 1
            rw [lintegral_finsetSum' _ (fun j _ => h_meas_term j)]
            rfl
    have h_y_le : ∀ y : Torus m × Circle1,
        (coneEnergyAt c y.1 y.2 G) ^ (p / 2) ≤
          ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
            ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) := by
      intro y
      calc (coneEnergyAt c y.1 y.2 G) ^ (p / 2)
          ≤ ((d + 1 : ℝ≥0∞) ^ (2 : ℝ) *
              ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y)) ^ (p / 2) :=
              ENNReal.rpow_le_rpow (h_ce_le y) (by positivity)
        _ = ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) *
              (∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y)) ^ (p / 2) :=
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ ≤ ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * ((d + 1 : ℝ≥0∞) ^ (p / 2) *
              ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2)) := by
              gcongr
              simpa only [Nat.cast_add, Nat.cast_one] using
                fin_sum_rpow_le (n := d + 1) (by positivity)
                  (fun j => squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y))
        _ = ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
              ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) := by
              ring
    have h_y_meas : ∀ j : Fin (d + 1),
        Measurable (fun y : Torus m × Circle1 => squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2)) := by
      intro j
      let X := (Torus m × Circle1) × ℂ
      let S_cone : Set X := {a : X | a.2 ∈ cone c a.1.2}
      have ht_cont : Continuous (fun a : X => boundaryPoint a.1.2) :=
        continuous_boundaryPoint.comp (continuous_snd.comp continuous_fst)
      have hS_cone : MeasurableSet S_cone := by
        have hS_eq : S_cone = {a : X | a.2 ∈ unitDisc} ∩ {a : X | ‖a.2 - boundaryPoint a.1.2‖ < c * (1 - ‖a.2‖)} := rfl
        rw [hS_eq]
        refine (isOpen_unitDisc.measurableSet.preimage continuous_snd.measurable).inter ?_
        exact measurableSet_lt (continuous_snd.sub ht_cont).norm.measurable
          (continuous_const.mul (continuous_const.sub continuous_snd.norm)).measurable
      have hX_open : IsOpen {a : X | a.2 ∈ unitDisc} := isOpen_unitDisc.preimage continuous_snd
      classical
      let Φ_ext : X → Fin (d + 1) → ℂ := fun a => if a.2 ∈ unitDisc then Φ (ray a.1.1 a.2) else 0
      have hr_joint : Continuous (fun a : X => ray a.1.1 a.2) :=
        ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have hΦ_ext_meas : Measurable Φ_ext :=
        measurable_ite_of_continuousOn hX_open
          (hd.continuousOn.comp hr_joint.continuousOn (fun a (ha : a.2 ∈ unitDisc) => ray_maps a.1.1 ha))
      have hd_Φj : Measurable (fun a : X => fderiv ℂ (fun x => Φ x j) (ray a.1.1 a.2) (ray a.1.1 1)) := by
        have hxy : Measurable (fun a : X => ray a.1.1 1) :=
          (ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).measurable
        have hEval : Continuous (fun q : ((Fin m → ℂ) →L[ℂ] ℂ) × (Fin m → ℂ) => q.1 q.2) :=
          isBoundedBilinearMap_apply.continuous
        exact hEval.measurable.comp (((measurable_fderiv ℂ (fun x => Φ x j)).comp hr_joint.measurable).prodMk hxy)
      have hp_joint : Measurable (fun a : X => deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j)) := by
        have h_sum_eq : ∀ a : X, deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j) =
            ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
              MvPolynomial.eval (j.removeNth (Φ_ext a)) ((Polynomial.derivative (slicePoly j F)).coeff k) *
                (Φ_ext a j) ^ k := by
          intro a; rw [Polynomial.deriv, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum]; rfl
        simp_rw [h_sum_eq]
        refine Finset.measurable_sum _ (fun k _ => Measurable.mul ?_ ?_)
        · have h_rem : Measurable (fun a : X => j.removeNth (Φ_ext a)) :=
            measurable_pi_iff.mpr (fun i => (measurable_pi_apply (j.succAbove i)).comp hΦ_ext_meas)
          exact (mvPoly_eval_continuous _).measurable.comp h_rem
        · exact ((measurable_pi_apply j).comp hΦ_ext_meas).pow_const k
      let H_joint : X → ℝ≥0∞ := S_cone.indicator (fun a => ‖fderiv ℂ (fun x => Φ x j) (ray a.1.1 a.2) (ray a.1.1 1) *
        deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ_ext a))) (slicePoly j F))) (Φ_ext a j)‖ₑ ^ 2)
      have hH_meas : Measurable H_joint := (((hd_Φj.mul hp_joint).eNorm).pow_const 2).indicator hS_cone
      have h_eq : ∀ y : Torus m × Circle1, squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) =
          ∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure := by
        intro y
        unfold squareEnergy
        rw [← lintegral_indicator (cone_measurable c y.2)]
        refine lintegral_congr (fun z => ?_)
        by_cases hzc : z ∈ cone c y.2
        · have h_Φ_diff : DifferentiableOn ℂ (fun x => Φ x j) (polydisc m) :=
            (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j).comp_differentiableOn hd
          have h_der : deriv (fun w => Φ (ray y.1 w) j) z =
              fderiv ℂ (fun x => Φ x j) (ray y.1 z) (ray y.1 1) := slice_deriv_eq h_Φ_diff y.1 hzc.1
          have hΦ_eq : Φ_ext (y, z) = Φ (ray y.1 z) := by simp [Φ_ext, hzc.1]
          have h_mem : (y, z) ∈ S_cone := hzc
          rw [Set.indicator_of_mem hzc]
          dsimp only [H_joint]
          rw [Set.indicator_of_mem h_mem]
          dsimp only [term]
          rw [h_der, hΦ_eq]
        · have h_not : (y, z) ∉ S_cone := hzc
          rw [Set.indicator_of_notMem hzc]
          dsimp only [H_joint]
          rw [Set.indicator_of_notMem h_not]
      have : SFinite areaMeasure := by unfold areaMeasure; infer_instance
      have h_m : Measurable (fun y : Torus m × Circle1 => ∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure) :=
        (show Measurable (Function.uncurry (fun y z => H_joint (y, z))) from hH_meas).lintegral_prod_right
      have h_fun : (fun y => squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2)) =
          fun y => (∫⁻ z : ℂ, H_joint (y, z) ∂areaMeasure) ^ (p / 2) := funext (fun y => by rw [h_eq y])
      rw [h_fun]
      exact h_m.pow_const (p / 2)
    have h_each_j : ∀ j : Fin (d + 1),
        ∫⁻ y : Torus m × Circle1, squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) ∂coneProduct m ≤
          C_slice j * A_geom j * polyHardy p (fun w => MvPolynomial.eval w F) := by
      intro j
      have h_cover : ∀ y : Torus m × Circle1,
          squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) =
            squareEnergy (areaMeasure.restrict (cone c y.2))
              ({z ∈ unitDisc | ∃ l ≥ 0, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}.indicator (term j y)) := by
        intro y
        unfold squareEnergy
        refine setLIntegral_congr_fun (cone_measurable c y.2) (fun z hz => ?_)
        have hz_mem : Φ (ray y.1 z) j ∈ unitDisc := (hΦ (ray_maps y.1 hz.1)) j
        obtain ⟨l, ab, hab, hcell⟩ := mem_activeMesh_exists hz_mem
        rw [Set.indicator_of_mem
          (show z ∈ {z ∈ unitDisc | ∃ l ≥ 0, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}
            from ⟨hz.1, l, Nat.zero_le l, ab, hab, hcell⟩)]
      have h_bd := hC_slice j 0 F
      have h_geom_eq : (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p (min (2 ^ k * scaleWidth 0) 1) j ^ (r / p)) ^ (p / r) =
          A_geom j := by
        have h_min : ∀ k : ℕ, min (2 ^ k * scaleWidth 0) 1 = 1 := by
          intro k
          simp only [scaleWidth, pow_zero, mul_one]
          exact min_eq_right (one_le_pow₀ one_le_two)
        simp_rw [h_min]
        rw [ENNReal.tsum_mul_right, mul_comm]
      calc ∫⁻ y : Torus m × Circle1, squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) ∂coneProduct m
          = ∫⁻ y : Torus m × Circle1, squareEnergy (areaMeasure.restrict (cone c y.2))
              ({z ∈ unitDisc | ∃ l ≥ 0, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}.indicator (term j y)) ^ (p / 2) ∂coneProduct m :=
              lintegral_congr (fun y => by rw [h_cover y])
        _ ≤ C_slice j * A_geom j * polyHardy p (fun w => MvPolynomial.eval w F) := by
              rw [h_geom_eq] at h_bd
              simpa only [mul_assoc] using h_bd
    rw [h_eq_prod]
    calc ∫⁻ y : Torus m × Circle1, (coneEnergyAt c y.1 y.2 G) ^ (p / 2) ∂coneProduct m
        ≤ ∫⁻ y : Torus m × Circle1, ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
            ∑ j : Fin (d + 1), squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) ∂coneProduct m :=
            lintegral_mono h_y_le
      _ = ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
            ∑ j : Fin (d + 1), ∫⁻ y : Torus m × Circle1,
              squareEnergy (areaMeasure.restrict (cone c y.2)) (term j y) ^ (p / 2) ∂coneProduct m := by
            rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)))
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)))]
            congr 1
            exact lintegral_finsetSum' _ (fun j _ => (h_y_meas j).aemeasurable)
      _ ≤ ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
            ∑ j : Fin (d + 1), C_slice j * A_geom j * polyHardy p (fun w => MvPolynomial.eval w F) := by
            gcongr with j; exact h_each_j j
      _ = ((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2) *
            C_slice_sum * polyHardy p (fun w => MvPolynomial.eval w F) := by
            rw [← Finset.sum_mul]; ring
  apply h_area.trans
  have hfinal := h_sliced.trans (show _ ≤ D * A * polyHardy p (fun w => MvPolynomial.eval w F) by
    gcongr)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hfinal) zero_le

lemma boundedness_of_A1 {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (hμ : ∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (hA1 : oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) F) ≤ C * polyHardy p (fun w => MvPolynomial.eval w F) := by
  obtain ⟨C, D, hC, hD, h⟩ := boundedness_of_A1_area_uniform (d := d) hp
  obtain ⟨K, hK, hK'⟩ := poisson_origin_bound hp hΦ
  let A := oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1
  refine ⟨C * (K + D * A), ENNReal.mul_ne_top hC
    (ENNReal.add_ne_top.mpr ⟨hK, ENNReal.mul_ne_top hD hA1⟩), fun F => ?_⟩
  rw [mul_assoc C, add_mul]
  exact (h hd hΦ hσ htrace hμ hA1 F).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hK' F) le_rfl) zero_le)

lemma single_cell_slice_bound {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (hμ : ∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (j : Fin (d + 1)) (q : ℕ × ℤ × ℤ) (hq : q.2 ∈ activeMesh q.1) :
    have c := 8 * (Real.pi + 1)
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
      ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone c y.2))
          ({z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}.indicator fun z =>
            deriv (fun w => Φ (ray y.1 w) j) z *
              deriv (fun u' => Polynomial.eval u'
                (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                (Φ (ray y.1 z) j)) ^ (p / 2) ∂coneProduct m ≤
        C * ∫⁻ u in Metric.ball (cellCenter q) (scaleWidth q.1 / 4),
          polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z))
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))) ∂areaMeasure := by
  let c : ℝ := 8 * (Real.pi + 1)
  have hc : 7 ≤ c := by dsimp [c]; linarith [Real.pi_pos]
  let r : ℝ := min (1 / 2) (p / 2)
  let L : ℕ := ⌈2 / r⌉₊ + 1
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hrp : r < p := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hp)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hLr : 1 < (L : ℝ) * r := by
    have h1 : 2 / r ≤ (⌈2 / r⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 / r + 1 ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
    have h3 : (2 / r + 1) * r ≤ (L : ℝ) * r := mul_le_mul_of_nonneg_right h2 hr.le
    have h2r : (2 / r + 1) * r = 2 + r := by field_simp [hr.ne']
    linarith
  let t_q : ℝ := scaleWidth q.1
  let c_q : ℂ := cellCenter q
  let a_q : ℝ := cellArcAngle q
  have ht_pos : 0 < t_q := scaleWidth_pos q.1
  have ht_le_one : t_q ≤ 1 := scaleWidth_le_one q.1
  obtain ⟨K_sep, hK_sep_top, hK_sep⟩ := polynomialWindowPeak_separation_pullback_uniform hp hc 1
  let C256 : ℝ≥0∞ := ENNReal.ofReal 256 ^ (p / 2)
  have hC256_top : C256 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  let C_ball : ℝ≥0∞ := ENNReal.ofReal (((t_q / 8) ^ 2) ^ (p / 2) / (t_q / 16) ^ 2)
  let C_tot : ℝ≥0∞ := C256 * K_sep * C_ball
  have hC_tot_top : C_tot ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC256_top hK_sep_top) ENNReal.ofReal_ne_top
  refine ⟨C_tot, hC_tot_top, fun F => ?_⟩
  obtain ⟨n, Q_pair, hQ_pair⟩ := polynomial_slice_derivative_cell_coordinates
    (ι := Unit) (fun _ => c_q) (fun _ => t_q / 8) (slicePoly j F)
  let Q : Fin n → MvPolynomial (Fin d) ℂ := Q_pair ()
  have hQ : ∀ v : Fin d → ℂ,
      ∑ k : Fin n, ‖MvPolynomial.eval v (Q k)‖ ^ 2 =
        ∫ z in Metric.ball c_q (t_q / 8),
          ‖deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval v) (slicePoly j F))) z‖ ^ 2
            ∂areaMeasure := fun v => hQ_pair () v
  have hQ_enorm : ∀ v : Fin d → ℂ,
      ∑ k : Fin n, ‖MvPolynomial.eval v (Q k)‖ₑ ^ 2 =
        ∫⁻ z in Metric.ball c_q (t_q / 8),
          ‖deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval v) (slicePoly j F))) z‖ₑ ^ 2
            ∂areaMeasure := by
    intro v
    have h_lhs : ∑ k : Fin n, ‖MvPolynomial.eval v (Q k)‖ₑ ^ 2 =
        ENNReal.ofReal (∑ k : Fin n, ‖MvPolynomial.eval v (Q k)‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl (fun k _ => by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])
    let dg := deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval v) (slicePoly j F)))
    have hdg_cont : Continuous dg := by
      have hdg_eq : dg = fun u => Polynomial.eval u (Polynomial.derivative
          (Polynomial.map (MvPolynomial.eval v) (slicePoly j F))) :=
        funext fun u => by dsimp [dg]; rw [Polynomial.deriv]
      rw [hdg_eq]; exact Polynomial.continuous _
    have hint_ball : IntegrableOn (fun z => ‖dg z‖ ^ 2) (Metric.ball c_q (t_q / 8)) areaMeasure := by
      have hint_v : IntegrableOn (fun z => ‖dg z‖ ^ 2) (Metric.ball c_q (t_q / 8)) volume :=
        (hdg_cont.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall c_q (t_q / 8)) |>.mono_set Metric.ball_subset_closedBall
      rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
      exact hint_v.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
    have h_rhs : ∫⁻ z in Metric.ball c_q (t_q / 8),
        ‖deriv (fun u => Polynomial.eval u (Polynomial.map (MvPolynomial.eval v) (slicePoly j F))) z‖ₑ ^ 2
          ∂areaMeasure = ENNReal.ofReal (∫ z in Metric.ball c_q (t_q / 8), ‖dg z‖ ^ 2 ∂areaMeasure) := by
      change (∫⁻ z in Metric.ball c_q (t_q / 8), ‖dg z‖ₑ ^ 2 ∂areaMeasure) =
        ENNReal.ofReal (∫ z in Metric.ball c_q (t_q / 8), ‖dg z‖ ^ 2 ∂areaMeasure)
      have hsq : ∀ z : ℂ, ‖dg z‖ₑ ^ 2 = ENNReal.ofReal (‖dg z‖ ^ 2) := fun z => by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [hsq]
      exact (ofReal_integral_eq_lintegral_ofReal hint_ball (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [h_lhs, hQ v, h_rhs]
  let E : Torus m → Set ℂ := fun u => {z ∈ unitDisc | Φ (ray u z) j ∈ meshCell q.1 q.2}
  let v_cell : Torus m × Circle1 → ℂ → ℂ := fun y z =>
    deriv (fun w => Φ (ray y.1 w) j) z *
      deriv (fun u' => Polynomial.eval u'
        (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
        (Φ (ray y.1 z) j)
  let a_cell : Torus m × Circle1 → Fin n → ℂ → ℂ := fun y k z =>
    deriv (fun w => Φ (ray y.1 w) j) z * MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k) / (t_q : ℂ)
  have hcell_bound : ∀ y : Torus m × Circle1, ∀ z ∈ E y.1,
      ‖v_cell y z‖ₑ ^ 2 ≤ ENNReal.ofReal 256 * ∑ k : Fin n, ‖a_cell y k z‖ₑ ^ 2 := by
    intro y z hz
    have hcell : Φ (ray y.1 z) j ∈ meshCell q.1 q.2 := hz.2
    have hball_sub : Metric.ball (Φ (ray y.1 z) j) (t_q / 16) ⊆ Metric.ball c_q (t_q / 8) := by
      intro u hu
      rw [Metric.mem_ball] at hu ⊢
      have hdist : dist (Φ (ray y.1 z) j) c_q ≤ t_q / 32 := by
        simpa [c_q, t_q] using meshCell_dist_le hcell
      have htri := dist_triangle u (Φ (ray y.1 z) j) c_q
      linarith
    have hdg_analytic : AnalyticOnNhd ℂ
        (fun u' => deriv (fun u'' => Polynomial.eval u''
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u')
        (Metric.closedBall (Φ (ray y.1 z) j) (t_q / 16)) := by
      have h_eq_p : (fun u' => deriv (fun u'' => Polynomial.eval u''
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u') =
          fun u' => Polynomial.eval u' (Polynomial.derivative
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) :=
        funext fun _ => by rw [Polynomial.deriv]
      rw [h_eq_p]
      exact ((Polynomial.differentiable _).differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
    have hsub := lintegral_ball_areaMeasure_submean (δ := t_q / 16) (by positivity) hdg_analytic
    have h_deriv_norm :
        ‖deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)‖ₑ ^ 2 ≤
        ENNReal.ofReal 256 * ENNReal.ofReal (t_q⁻¹ ^ 2) *
          ∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2 := by
      have h_le_c : ENNReal.ofReal (‖deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)‖ ^ 2) ≤
          ENNReal.ofReal (((t_q / 16) ^ 2)⁻¹ *
            ∫ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16),
              ‖deriv (fun u' => Polynomial.eval u'
                (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u‖ ^ 2
                ∂areaMeasure) := ENNReal.ofReal_le_ofReal hsub
      have h_lhs_eq : ENNReal.ofReal (‖deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
          (Φ (ray y.1 z) j)‖ ^ 2) =
          ‖deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
            (Φ (ray y.1 z) j)‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have h_int_mono : ENNReal.ofReal (∫ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16),
          ‖deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u‖ ^ 2
            ∂areaMeasure) ≤
          ∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2 := by
        let dg_z := deriv (fun u' => Polynomial.eval u'
          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
        have hdg_z_cont : Continuous dg_z := by
          have : dg_z = fun u' => Polynomial.eval u' (Polynomial.derivative
              (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) :=
            funext fun u' => by dsimp only [dg_z]; rw [Polynomial.deriv]
          rw [this]; exact Polynomial.continuous _
        have hint_z : IntegrableOn (fun u => ‖dg_z u‖ ^ 2) (Metric.ball (Φ (ray y.1 z) j) (t_q / 16)) areaMeasure := by
          have hv : IntegrableOn (fun u => ‖dg_z u‖ ^ 2) (Metric.ball (Φ (ray y.1 z) j) (t_q / 16)) volume :=
            (hdg_z_cont.norm.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall _ _) |>.mono_set Metric.ball_subset_closedBall
          rw [IntegrableOn, areaMeasure, Measure.restrict_smul]
          exact hv.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
        have h_ofReal_eq : ENNReal.ofReal (∫ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16), ‖dg_z u‖ ^ 2 ∂areaMeasure) =
            ∫⁻ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16), ‖dg_z u‖ₑ ^ 2 ∂areaMeasure := by
          have hsq : ∀ u : ℂ, ‖dg_z u‖ₑ ^ 2 = ENNReal.ofReal (‖dg_z u‖ ^ 2) := fun u => by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          simp_rw [hsq]
          exact ofReal_integral_eq_lintegral_ofReal hint_z (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        rw [← h_lhs_eq] at *
        calc ENNReal.ofReal (∫ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16), ‖dg_z u‖ ^ 2 ∂areaMeasure)
            = ∫⁻ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16), ‖dg_z u‖ₑ ^ 2 ∂areaMeasure := h_ofReal_eq
          _ ≤ ∫⁻ u in Metric.ball c_q (t_q / 8), ‖dg_z u‖ₑ ^ 2 ∂areaMeasure :=
              lintegral_mono_set hball_sub
          _ = ∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2 :=
              (hQ_enorm (j.removeNth (Φ (ray y.1 z)))).symm
      rw [h_lhs_eq, ENNReal.ofReal_mul (by positivity)] at h_le_c
      have h_area_eq : ENNReal.ofReal (((t_q / 16) ^ 2)⁻¹) = ENNReal.ofReal 256 * ENNReal.ofReal (t_q⁻¹ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1; field_simp [ht_pos.ne']; norm_num
      calc ‖deriv (fun u' => Polynomial.eval u'
            (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
            (Φ (ray y.1 z) j)‖ₑ ^ 2
          ≤ ENNReal.ofReal (((t_q / 16) ^ 2)⁻¹) *
              ENNReal.ofReal (∫ u in Metric.ball (Φ (ray y.1 z) j) (t_q / 16),
                ‖deriv (fun u' => Polynomial.eval u'
                  (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F))) u‖ ^ 2
                  ∂areaMeasure) := h_le_c
        _ ≤ (ENNReal.ofReal 256 * ENNReal.ofReal (t_q⁻¹ ^ 2)) *
              ∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2 := by
              rw [h_area_eq]; gcongr
    calc ‖v_cell y z‖ₑ ^ 2
        = ‖deriv (fun w => Φ (ray y.1 w) j) z‖ₑ ^ 2 *
            ‖deriv (fun u' => Polynomial.eval u'
              (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
              (Φ (ray y.1 z) j)‖ₑ ^ 2 := by
            dsimp [v_cell]; rw [eNorm_mul, mul_pow]
      _ ≤ ‖deriv (fun w => Φ (ray y.1 w) j) z‖ₑ ^ 2 *
            (ENNReal.ofReal 256 * ENNReal.ofReal (t_q⁻¹ ^ 2) *
              ∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2) := by
            gcongr
      _ = ENNReal.ofReal 256 * ∑ k : Fin n,
            (‖deriv (fun w => Φ (ray y.1 w) j) z‖ₑ ^ 2 *
              ‖MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)‖ₑ ^ 2 * ENNReal.ofReal (t_q⁻¹ ^ 2)) := by
            simp only [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ = ENNReal.ofReal 256 * ∑ k : Fin n, ‖a_cell y k z‖ₑ ^ 2 := by
            congr 1; refine Finset.sum_congr rfl (fun k _ => ?_)
            dsimp [a_cell]
            rw [div_eq_mul_inv, eNorm_mul, eNorm_mul, mul_pow, mul_pow]
            congr 1
            have hinv : ‖((t_q : ℂ)⁻¹)‖ₑ ^ 2 = ENNReal.ofReal (t_q⁻¹ ^ 2) := by
              have h_tn : ‖(t_q : ℂ)⁻¹‖ = t_q⁻¹ := by
                rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
              rw [← ofReal_norm, h_tn, ← ENNReal.ofReal_pow (by positivity)]
            rw [hinv]
  have hstep1 :
      ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (v_cell y)) ^ (p / 2) ∂coneProduct m ≤
      C256 * familyAreaPower (coneProduct m) (fun u => areaMeasure.restrict (cone c u.2)) p
        (fun y k => (E y.1).indicator (a_cell y k)) := by
    unfold familyAreaPower familyEnergy
    rw [← lintegral_const_mul' _ _ hC256_top]
    refine lintegral_mono (fun y => ?_)
    have h_sq_le : squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (v_cell y)) ≤
        ENNReal.ofReal 256 * ∑ k : Fin n,
          squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (a_cell y k)) := by
      unfold squareEnergy
      calc ∫⁻ z in cone c y.2, ‖(E y.1).indicator (v_cell y) z‖ₑ ^ 2 ∂areaMeasure
          ≤ ∫⁻ z in cone c y.2, ENNReal.ofReal 256 * ∑ k : Fin n, ‖(E y.1).indicator (a_cell y k) z‖ₑ ^ 2 ∂areaMeasure := by
              refine lintegral_mono (fun z => ?_)
              by_cases hz : z ∈ E y.1
              · simp only [Set.indicator_of_mem hz]; exact hcell_bound y z hz
              · simp [Set.indicator_of_notMem hz]
        _ = ENNReal.ofReal 256 * ∑ k : Fin n,
              ∫⁻ z in cone c y.2, ‖(E y.1).indicator (a_cell y k) z‖ₑ ^ 2 ∂areaMeasure := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            have h_meas_a : ∀ k : Fin n,
                AEMeasurable (fun z => ‖(E y.1).indicator (a_cell y k) z‖ₑ ^ 2) (areaMeasure.restrict (cone c y.2)) := by
              intro k
              have hcomp : ContinuousOn (fun z => Φ (ray y.1 z)) unitDisc :=
                hd.continuousOn.comp (ray_joint.comp (continuous_const.prodMk continuous_id)).continuousOn
                  (fun z hz => ray_maps y.1 (show z ∈ unitDisc from hz))
              have h_ud_open : IsOpen unitDisc := isOpen_unitDisc
              have hd_j : DifferentiableOn ℂ (fun w => Φ (ray y.1 w) j) unitDisc :=
                slice_diff ((differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) j).comp_differentiableOn hd) y.1
              have hv_cont : ContinuousOn (fun w => deriv (fun x => Φ (ray y.1 x) j) w) unitDisc :=
                (hd_j.analyticOnNhd h_ud_open).deriv.continuousOn
              have hrem_cont : Continuous (j.removeNth (α := fun _ => ℂ)) :=
                continuous_pi (fun i => continuous_apply (j.succAbove i))
              have hQ_cont : ContinuousOn (fun z => MvPolynomial.eval (j.removeNth (Φ (ray y.1 z))) (Q k)) unitDisc :=
                (mvPoly_eval_continuous (Q k)).continuousOn.comp
                  (hrem_cont.continuousOn.comp hcomp (fun _ _ => Set.mem_univ _)) (fun _ _ => Set.mem_univ _)
              have ha_cont : ContinuousOn (fun z => a_cell y k z) unitDisc :=
                (hv_cont.mul hQ_cont).div_const (t_q : ℂ)
              have hE_meas : MeasurableSet (E y.1) := by
                have hcont_on : ContinuousOn (fun z => Φ (ray y.1 z)) unitDisc := hcomp
                have hcont_res : Continuous (unitDisc.domRestrict fun z => Φ (ray y.1 z)) :=
                  continuousOn_iff_continuous_domRestrict.mp hcont_on
                have hmeas_res : MeasurableSet ((unitDisc.domRestrict fun z => Φ (ray y.1 z)) ⁻¹'
                    {w | w j ∈ meshCell q.1 q.2}) :=
                  ((measurableSet_meshCell q.1 q.2).preimage (measurable_pi_apply j)).preimage hcont_res.measurable
                have hemb : MeasurableEmbedding (Subtype.val : unitDisc → ℂ) :=
                  MeasurableEmbedding.subtype_coe isOpen_unitDisc.measurableSet
                have hEeq : E y.1 = Subtype.val ''
                    ((unitDisc.domRestrict fun z => Φ (ray y.1 z)) ⁻¹' {w | w j ∈ meshCell q.1 q.2}) := by
                  ext z
                  simp only [E, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists, Set.domRestrict_apply]
                  constructor
                  · intro ⟨hz1, hz2⟩; exact ⟨z, hz1, hz2, rfl⟩
                  · rintro ⟨w, hw1, hw2, rfl⟩; exact ⟨hw1, hw2⟩
                rw [hEeq]
                exact hemb.measurableSet_image.mpr hmeas_res
              have h_aem_u : AEMeasurable (fun z => ‖a_cell y k z‖ₑ ^ 2) (areaMeasure.restrict unitDisc) :=
                ((ha_cont.aestronglyMeasurable isOpen_unitDisc.measurableSet).aemeasurable).eNorm.pow_const 2
              exact (h_aem_u.mono_measure (Measure.restrict_mono (fun z (hz : z ∈ cone c y.2) => hz.1) le_rfl)).indicator hE_meas |>.congr
                (ae_of_all _ fun z => by by_cases hz : z ∈ E y.1 <;> simp [Set.indicator, hz])
            exact lintegral_finsetSum' _ (fun k _ => h_meas_a k)
    calc squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (v_cell y)) ^ (p / 2)
        ≤ (ENNReal.ofReal 256 * ∑ k : Fin n,
            squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (a_cell y k))) ^ (p / 2) :=
            ENNReal.rpow_le_rpow h_sq_le (by positivity)
      _ = C256 * (∑ k : Fin n,
            squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (a_cell y k))) ^ (p / 2) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  have hstep2 := hK_sep (N := n) (Φ := Φ) hd hΦ hσ htrace j (fun _ => a_q) (fun _ => t_q)
    (fun _ => ⟨ht_pos, ht_le_one⟩) Q (fun u _ => E u)
    (fun u _ z hz => meshCell_mem_discWindow hz.2)
  have hstep3 :
      ∫⁻ w : Fin (d + 1) → ℂ,
        ‖peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
          (fun k => MvPolynomial.eval (j.removeNth w) (Q k))‖ₑ ^ p ∂Measure.map W (torusMeasure m) ≤
      C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
        polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z))
          ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))) ∂areaMeasure := by
    have h_pt_ae : ∀ᵐ w ∂Measure.map W (torusMeasure m),
        ‖peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
          (fun k => MvPolynomial.eval (j.removeNth w) (Q k))‖ₑ ^ p ≤
        C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
          ‖MvPolynomial.eval (j.removeNth w)
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p ∂areaMeasure := by
      filter_upwards [hμ] with w hw
      have h_pk : ‖peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
            (fun k => MvPolynomial.eval (j.removeNth w) (Q k))‖ₑ ^ p ≤
          (∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth w) (Q k)‖ₑ ^ 2) ^ (p / 2) := by
        rw [euclidean_enorm_power _ hp.le]
        refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ => ?_) (by positivity)
        have h_coord : (peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
            (fun k => MvPolynomial.eval (j.removeNth w) (Q k))).ofLp k =
            windowPeak t_q (boundaryPoint a_q) (w j) 1 * MvPolynomial.eval (j.removeNth w) (Q k) := by
          dsimp [peakVector]; rw [mul_boundaryPoint_discAngle]
        rw [h_coord, eNorm_mul, mul_pow]
        have h_wp_le : ‖windowPeak t_q (boundaryPoint a_q) (w j) 1‖ₑ ≤ 1 := by
          have h_denom := window_denom_lower ht_pos ht_le_one (norm_boundaryPoint a_q) (hw j)
          have h_wp_norm : ‖windowPeak t_q (boundaryPoint a_q) (w j) 1‖ ≤ 1 := by
            dsimp [windowPeak]
            rw [pow_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
            exact div_le_one_of_le₀ h_denom (norm_nonneg _)
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr h_wp_norm
        calc ‖windowPeak t_q (boundaryPoint a_q) (w j) 1‖ₑ ^ 2 * ‖MvPolynomial.eval (j.removeNth w) (Q k)‖ₑ ^ 2
            ≤ 1 ^ 2 * ‖MvPolynomial.eval (j.removeNth w) (Q k)‖ₑ ^ 2 := by gcongr
          _ = ‖MvPolynomial.eval (j.removeNth w) (Q k)‖ₑ ^ 2 := by simp
      have h_sub_lp : (∑ k : Fin n, ‖MvPolynomial.eval (j.removeNth w) (Q k)‖ₑ ^ 2) ^ (p / 2) ≤
          C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
            ‖MvPolynomial.eval (j.removeNth w)
              ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p ∂areaMeasure := by
        rw [hQ_enorm (j.removeNth w)]
        let h_slice : ℂ → ℂ := fun u =>
          deriv (fun u' => Polynomial.eval u' (Polynomial.map (MvPolynomial.eval (j.removeNth w)) (slicePoly j F))) u
        have h_diff_slice : DifferentiableOn ℂ h_slice (Metric.ball c_q (t_q / 4)) := by
          have : h_slice = fun u => Polynomial.eval u (Polynomial.derivative
              (Polynomial.map (MvPolynomial.eval (j.removeNth w)) (slicePoly j F))) :=
            funext fun u => by dsimp [h_slice]; rw [Polynomial.deriv]
          rw [this]; exact (Polynomial.differentiable _).differentiableOn
        have h_bl := ball_l2_pow_le_ball_lp hp ht_pos h_diff_slice
        have h_ev_u : ∀ u : ℂ, h_slice u = MvPolynomial.eval (j.removeNth w)
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u)) := by
          intro u
          dsimp [h_slice]
          rw [Polynomial.deriv, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum]
          conv_rhs => rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
          refine Finset.sum_congr rfl (fun k _ => by simp [map_mul, map_pow, MvPolynomial.eval_C])
        calc (∫⁻ z in Metric.ball c_q (t_q / 8), ‖h_slice z‖ₑ ^ 2 ∂areaMeasure) ^ (p / 2)
            ≤ C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4), ‖h_slice u‖ₑ ^ p ∂areaMeasure := h_bl
          _ = C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4), ‖MvPolynomial.eval (j.removeNth w)
                ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p ∂areaMeasure := by
              congr 1; exact setLIntegral_congr_fun measurableSet_ball (fun u _ => by rw [h_ev_u u])
      exact h_pk.trans h_sub_lp
    have h_pf_rem := pushforward_for_holomorphic_tests (W := fun x => j.removeNth (W x)) (σ := σ)
      ((differentiable_pi.mpr (fun i => differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d + 1) => ℂ) (j.succAbove i))).comp_differentiableOn hd)
      (fun z hz i => hΦ hz (j.succAbove i)) hσ (by
        filter_upwards [htrace] with x hx
        exact ((continuous_pi (fun i => continuous_apply (j.succAbove i))).continuousAt.tendsto).comp hx)
    have h_joint_meas : Measurable (fun p_wu : (Fin (d + 1) → ℂ) × ℂ =>
        ‖MvPolynomial.eval (j.removeNth p_wu.1)
          ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C p_wu.2))‖ₑ ^ p) := by
      have h_eq : (fun p_wu : (Fin (d + 1) → ℂ) × ℂ =>
          MvPolynomial.eval (j.removeNth p_wu.1)
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C p_wu.2))) =
          fun p_wu => ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
            MvPolynomial.eval (j.removeNth p_wu.1) ((Polynomial.derivative (slicePoly j F)).coeff k) * p_wu.2 ^ k := by
        ext p_wu
        rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
        refine Finset.sum_congr rfl (fun k _ => by rw [map_mul, map_pow, MvPolynomial.eval_C])
      have h_cont : Continuous (fun p_wu : (Fin (d + 1) → ℂ) × ℂ =>
          ∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
            MvPolynomial.eval (j.removeNth p_wu.1) ((Polynomial.derivative (slicePoly j F)).coeff k) * p_wu.2 ^ k) := by
        induction (Polynomial.derivative (slicePoly j F)).support using Finset.induction with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          refine (Continuous.mul ?_ (continuous_snd.pow k)).add ih
          exact (mvPoly_eval_continuous _).comp
            ((continuous_pi (fun i => continuous_apply (j.succAbove i))).comp continuous_fst)
      have h_m : (fun p_wu : (Fin (d + 1) → ℂ) × ℂ =>
            ‖MvPolynomial.eval (j.removeNth p_wu.1)
              ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C p_wu.2))‖ₑ ^ p) =
          fun p_wu => ‖∑ k ∈ (Polynomial.derivative (slicePoly j F)).support,
            MvPolynomial.eval (j.removeNth p_wu.1) ((Polynomial.derivative (slicePoly j F)).coeff k) * p_wu.2 ^ k‖ₑ ^ p :=
        funext fun p_wu => by rw [congrFun h_eq p_wu]
      rw [h_m]; exact (h_cont.measurable.eNorm).pow_const p
    have : IsProbabilityMeasure (Measure.map W (torusMeasure m)) :=
      (pushforward_for_holomorphic_tests hd hΦ hσ htrace).1
    have : SFinite (Measure.map W (torusMeasure m)) := inferInstance
    have : SFinite (areaMeasure.restrict (Metric.ball c_q (t_q / 4))) := by
      unfold areaMeasure; infer_instance
    calc ∫⁻ w : Fin (d + 1) → ℂ,
          ‖peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
            (fun k => MvPolynomial.eval (j.removeNth w) (Q k))‖ₑ ^ p ∂Measure.map W (torusMeasure m)
        ≤ ∫⁻ w : Fin (d + 1) → ℂ,
            C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
              ‖MvPolynomial.eval (j.removeNth w)
                ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p ∂areaMeasure
            ∂Measure.map W (torusMeasure m) := lintegral_mono_ae h_pt_ae
      _ = C_ball * ∫⁻ w : Fin (d + 1) → ℂ, ∫⁻ u in Metric.ball c_q (t_q / 4),
            ‖MvPolynomial.eval (j.removeNth w)
              ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p ∂areaMeasure
            ∂Measure.map W (torusMeasure m) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4), ∫⁻ w : Fin (d + 1) → ℂ,
            ‖MvPolynomial.eval (j.removeNth w)
              ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))‖ₑ ^ p
              ∂Measure.map W (torusMeasure m) ∂areaMeasure := by
          congr 1; exact lintegral_lintegral_swap h_joint_meas.aemeasurable
      _ = C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
            polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z))
              ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))) ∂areaMeasure := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_ball (fun u _ => ?_)
          let P_u := (Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u)
          have hW_meas : AEMeasurable W (torusMeasure m) := by
            refine aemeasurable_of_tendsto_metrizable_ae
              (f := fun n u => Φ (ray u (radii (σ n)).val)) Filter.atTop (fun n => ?_) htrace
            exact (hd.continuousOn.comp_continuous (continuous_ray_radius (radii (σ n)))
              (fun u => ray_maps u (show ((radii (σ n)).val : ℂ) ∈ unitDisc from by
                change ‖((radii (σ n)).val : ℂ)‖ < 1
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radii (σ n)).2.1]
                exact (radii (σ n)).2.2))).measurable.aemeasurable
          have h_rem_map : Measure.map (fun x => j.removeNth (W x)) (torusMeasure m) =
              Measure.map j.removeNth (Measure.map W (torusMeasure m)) := by
            rw [Measure.map_congr hW_meas.ae_eq_mk]
            have h1 : (fun x => j.removeNth (W x)) =ᵐ[torusMeasure m] (fun x => j.removeNth (hW_meas.mk W x)) :=
              hW_meas.ae_eq_mk.mono (fun x hx => congrArg j.removeNth hx)
            rw [Measure.map_congr h1]
            exact (Measure.map_map (continuous_pi (fun i => continuous_apply (j.succAbove i))).measurable
              hW_meas.measurable_mk).symm
          have h_int_w : ∫⁻ w : Fin (d + 1) → ℂ, ‖MvPolynomial.eval (j.removeNth w) P_u‖ₑ ^ p
                ∂Measure.map W (torusMeasure m) =
              ∫⁻ v : Fin d → ℂ, ‖MvPolynomial.eval v P_u‖ₑ ^ p
                ∂Measure.map (fun x => j.removeNth (W x)) (torusMeasure m) := by
            rw [h_rem_map]
            exact (lintegral_map (((mvPoly_eval_continuous P_u).measurable.eNorm).pow_const p)
              (continuous_pi (fun i => continuous_apply (j.succAbove i))).measurable).symm
          rw [h_int_w]
          exact (h_pf_rem.2.2 p hp (fun v => MvPolynomial.eval v P_u)
            (mvPoly_eval_continuous P_u) (mvPoly_eval_differentiable P_u).differentiableOn).symm
  calc ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone c y.2)) ((E y.1).indicator (v_cell y)) ^ (p / 2) ∂coneProduct m
      ≤ C256 * familyAreaPower (coneProduct m) (fun u => areaMeasure.restrict (cone c u.2)) p
          (fun y k => (E y.1).indicator (a_cell y k)) := hstep1
    _ ≤ C256 * (K_sep * ∫⁻ w : Fin (d + 1) → ℂ,
          ‖peakVector 1 (fun _ : Fin n => a_q) (fun _ : Fin n => t_q) (discAngle (w j)) ‖w j‖
            (fun k => MvPolynomial.eval (j.removeNth w) (Q k))‖ₑ ^ p ∂Measure.map W (torusMeasure m)) := by
          gcongr
    _ ≤ C256 * (K_sep * (C_ball * ∫⁻ u in Metric.ball c_q (t_q / 4),
          polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z))
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))) ∂areaMeasure)) := by
          gcongr
    _ = C_tot * ∫⁻ u in Metric.ball c_q (t_q / 4),
          polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z))
            ((Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u))) ∂areaMeasure := by
          dsimp [C_tot]; ring

private lemma strictMono_eq_of_range_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    have h0 : f 0 = g 0 := by
      have hg0 : g 0 ∈ Set.range f := hr ▸ ⟨0, rfl⟩
      have hf0 : f 0 ∈ Set.range g := hr.symm ▸ ⟨0, rfl⟩
      rcases hg0 with ⟨i, hi⟩
      rcases hf0 with ⟨k, hk⟩
      exact le_antisymm ((hf.monotone (Fin.zero_le i)).trans_eq hi) ((hg.monotone (Fin.zero_le k)).trans_eq hk)
    have h_succ_range : Set.range (fun i : Fin n => f i.succ) = Set.range (fun i : Fin n => g i.succ) := by
      ext x; constructor
      · rintro ⟨i, rfl⟩
        have hx : f i.succ ∈ Set.range g := hr ▸ ⟨i.succ, rfl⟩
        rcases hx with ⟨k, hk⟩
        obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (fun hk0 => by
          have : f 0 = f i.succ := h0.trans (hk0 ▸ hk)
          exact (Fin.succ_ne_zero i) (hf.injective this).symm)
        exact ⟨k', hk⟩
      · rintro ⟨i, rfl⟩
        have hx : g i.succ ∈ Set.range f := hr.symm ▸ ⟨i.succ, rfl⟩
        rcases hx with ⟨k, hk⟩
        obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero (fun hk0 => by
          have : g 0 = g i.succ := h0.symm.trans (hk0 ▸ hk)
          exact (Fin.succ_ne_zero i) (hg.injective this).symm)
        exact ⟨k', hk⟩
    have h_tail : (fun i : Fin n => f i.succ) = (fun i : Fin n => g i.succ) :=
      ih (hf.comp Fin.strictMono_succ) (hg.comp Fin.strictMono_succ) h_succ_range
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · exact h0
    · exact congrFun h_tail k

private lemma discWindowTestBound_of_lt_top' {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ)) {p s : ℝ}
    (j : Fin (d + 1)) (hA : oneCoordinateTestPowerConstant μ p s j ≠ ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ DiscWindowTestBound μ (Measure.map boundaryValues (torusMeasure d))
      (fun w => w j) j.removeNth (fun f => ∃ P, f = fun w => MvPolynomial.eval w P) p s M := by
  have hlt : oneCoordinateTestPowerConstant μ p s j < ⊤ := lt_top_iff_ne_top.mpr hA
  unfold oneCoordinateTestPowerConstant at hlt
  rw [iInf_lt_iff] at hlt
  obtain ⟨⟨M, hM⟩, hM_lt⟩ := hlt
  exact ⟨M, hM_lt.ne_top, hM⟩

private lemma lt_top_of_discWindowTestBound {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ)) {p s : ℝ}
    (j : Fin (d + 1)) {M : ℝ≥0∞} (hM_top : M ≠ ⊤)
    (hM : DiscWindowTestBound μ (Measure.map boundaryValues (torusMeasure d))
      (fun w => w j) j.removeNth (fun f => ∃ P, f = fun w => MvPolynomial.eval w P) p s M) :
    oneCoordinateTestPowerConstant μ p s j ≠ ⊤ := by
  have h_le : oneCoordinateTestPowerConstant μ p s j ≤ M :=
    iInf_le (fun x : {M : ℝ≥0∞ // DiscWindowTestBound μ (Measure.map boundaryValues (torusMeasure d))
      (fun w => w j) j.removeNth (fun f => ∃ P, f = fun w => MvPolynomial.eval w P) p s M} => x.1) ⟨M, hM⟩
  exact ne_top_of_le_ne_top hM_top h_le

private lemma oneCoordinate_removeNth_le {m d : ℕ} {p s : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 2) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 2)))
    {W : Torus m → Fin (d + 2) → ℂ} {σ : ℕ → ℕ}
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (j : Fin (d + 2)) :
    oneCoordinateTestPowerConstantTotal (Measure.map (fun x => j.removeNth (W x)) (torusMeasure m)) p s ≤
      oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p s := by
  have hW_meas : AEMeasurable W (torusMeasure m) := by
    refine aemeasurable_of_tendsto_metrizable_ae
      (f := fun n u => Φ (ray u (radii (σ n)).val)) Filter.atTop (fun n => ?_) htrace
    exact (hd.continuousOn.comp_continuous (continuous_ray_radius (radii (σ n)))
      (fun u => ray_maps u (show ((radii (σ n)).val : ℂ) ∈ unitDisc from by
        change ‖((radii (σ n)).val : ℂ)‖ < 1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radii (σ n)).2.1]
        exact (radii (σ n)).2.2))).measurable.aemeasurable
  have h_rem_map : Measure.map (fun x => j.removeNth (W x)) (torusMeasure m) =
      Measure.map j.removeNth (Measure.map W (torusMeasure m)) := by
    rw [Measure.map_congr hW_meas.ae_eq_mk]
    have h1 : (fun x => j.removeNth (W x)) =ᵐ[torusMeasure m] (fun x => j.removeNth (hW_meas.mk W x)) :=
      hW_meas.ae_eq_mk.mono (fun x hx => congrArg j.removeNth hx)
    rw [Measure.map_congr h1]
    exact (Measure.map_map (continuous_pi (fun i => continuous_apply (j.succAbove i))).measurable
      hW_meas.measurable_mk).symm
  unfold oneCoordinateTestPowerConstantTotal
  refine iSup_le (fun k' : Fin (d + 1) => ?_)
  let j' : Fin (d + 2) := j.succAbove k'
  refine le_trans ?_ (le_iSup (oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p s) j')
  unfold oneCoordinateTestPowerConstant
  refine le_iInf (fun ⟨M, hM⟩ => ?_)
  refine iInf_le_of_le ⟨M, fun N a t v ht hv => ?_⟩ le_rfl
  choose P hP using hv
  have hj_ne : j ≠ j' := (Fin.succAbove_ne j k').symm
  obtain ⟨j_in_rem, hj_in_rem⟩ := Fin.exists_succAbove_eq hj_ne
  let g₁ : Fin d → Fin (d + 2) := fun i => j.succAbove (k'.succAbove i)
  let g₂ : Fin d → Fin (d + 2) := fun i => j'.succAbove (j_in_rem.succAbove i)
  have hg₁ : StrictMono g₁ := (Fin.strictMono_succAbove j).comp (Fin.strictMono_succAbove k')
  have hg₂ : StrictMono g₂ := (Fin.strictMono_succAbove j').comp (Fin.strictMono_succAbove j_in_rem)
  have hrng : Set.range g₁ = Set.range g₂ := by
    ext x
    simp only [g₁, g₂, Set.mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      have hx1 : j.succAbove (k'.succAbove i) ≠ j' := by
        intro heq
        exact Fin.succAbove_ne k' i ((Fin.strictMono_succAbove j).injective heq)
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hx1
      have hy_ne : y ≠ j_in_rem := fun h => by
        have : j.succAbove (k'.succAbove i) = j := by rw [← hy, h, hj_in_rem]
        exact Fin.succAbove_ne j _ this
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hy_ne
      exact ⟨i', by rw [hi', hy]⟩
    · rintro ⟨i, rfl⟩
      have hx1 : j'.succAbove (j_in_rem.succAbove i) ≠ j := by
        intro heq
        have : j_in_rem.succAbove i = j_in_rem :=
          (Fin.strictMono_succAbove j').injective (heq.trans hj_in_rem.symm)
        exact Fin.succAbove_ne j_in_rem i this
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hx1
      have hy_ne : y ≠ k' := fun h => by
        have : j'.succAbove (j_in_rem.succAbove i) = j' := by rw [← hy, h]
        exact Fin.succAbove_ne j' _ this
      obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hy_ne
      exact ⟨i', by rw [hi', hy]⟩
  have hg_eq : g₁ = g₂ := strictMono_eq_of_range_eq hg₁ hg₂ hrng
  let Q : Fin N → MvPolynomial (Fin (d + 1)) ℂ := fun i => MvPolynomial.rename j_in_rem.succAbove (P i)
  have hQ_eq : ∀ (i : Fin N) (w : Fin (d + 2) → ℂ),
      MvPolynomial.eval (j'.removeNth w) (Q i) = v i (k'.removeNth (j.removeNth w)) := by
    intro i w
    dsimp only [Q]
    rw [hP i, MvPolynomial.eval_rename]
    have he : j'.removeNth w ∘ j_in_rem.succAbove = k'.removeNth (j.removeNth w) :=
      funext fun a => congrArg w (congrFun hg_eq a).symm
    rw [he]
  have h_test := hM N a t (fun i w => MvPolynomial.eval w (Q i)) ht (fun i => ⟨Q i, rfl⟩)
  have h_lhs : testPower p (Measure.map (fun x => j.removeNth (W x)) (torusMeasure m))
        (fun i => (fun w => w k') ⁻¹' discWindow (a i) (t i)) (fun i x => v i (k'.removeNth x)) =
      testPower p (Measure.map W (torusMeasure m))
        (fun i => (fun w => w j') ⁻¹' discWindow (a i) (t i)) (fun i x => MvPolynomial.eval (j'.removeNth x) (Q i)) := by
    rw [h_rem_map]
    unfold testPower
    have hm_int : Measurable (fun y : Fin (d + 1) → ℂ =>
        (∑ i : Fin N, ((fun w : Fin (d + 1) → ℂ => w k') ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (k'.removeNth x)‖ₑ ^ 2) y) ^ (p / 2)) := by
      classical
      refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
      have hm_v : Measurable (fun y : Fin (d + 1) → ℂ => ‖v i (k'.removeNth y)‖ₑ ^ 2) := by
        have h_fn : (fun y : Fin (d + 1) → ℂ => ‖v i (k'.removeNth y)‖ₑ ^ 2) =
            fun y => ‖MvPolynomial.eval (k'.removeNth y) (P i)‖ₑ ^ 2 := funext fun y => by rw [hP i]
        rw [h_fn]
        exact (((mvPoly_eval_continuous (P i)).measurable.comp
          (continuous_pi (fun a => continuous_apply (k'.succAbove a))).measurable).eNorm).pow_const 2
      have hm_s : MeasurableSet ((fun y : Fin (d + 1) → ℂ => y k') ⁻¹' discWindow (a i) (t i)) := by
        have h_eq : discWindow (a i) (t i) =
            {z : ℂ | ‖z‖ ≤ 1} ∩ (fun z : ℂ => (discAngle z, ‖z‖)) ⁻¹' polarWindow (a i) (t i) 1 := by
          ext z
          constructor
          · intro hz
            rcases hz with ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩
            have hnorm : ‖(r : ℂ) * boundaryPoint θ‖ ≤ 1 := by
              rw [norm_mul, norm_boundaryPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by linarith [hr.1, (ht i).2.2])]
              exact hr.2
            exact ⟨hnorm, (mem_discWindow_iff (ht i).2.2 hnorm).mp ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩⟩
          · intro ⟨hz1, hz2⟩
            exact (mem_discWindow_iff (ht i).2.2 hz1).mpr hz2
        rw [h_eq]
        refine ((measurableSet_le continuous_norm.measurable measurable_const).inter
          ((measurable_polarWindow (a i) (t i) 1).preimage
            (measurable_discAngle.prodMk continuous_norm.measurable))).preimage (measurable_pi_apply k')
      exact hm_v.indicator hm_s
    rw [lintegral_map hm_int (continuous_pi (fun i => continuous_apply (j.succAbove i))).measurable]
    refine lintegral_congr (fun w => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hw : w j' ∈ discWindow (a i) (t i)
    · have hw' : j.removeNth w ∈ (fun x => x k') ⁻¹' discWindow (a i) (t i) := hw
      have hw'' : w ∈ (fun x => x j') ⁻¹' discWindow (a i) (t i) := hw
      rw [Set.indicator_of_mem hw', Set.indicator_of_mem hw'']
      dsimp only
      rw [hQ_eq i w]
    · have hw' : j.removeNth w ∉ (fun x => x k') ⁻¹' discWindow (a i) (t i) := hw
      have hw'' : w ∉ (fun x => x j') ⁻¹' discWindow (a i) (t i) := hw
      rw [Set.indicator_of_notMem hw', Set.indicator_of_notMem hw'']
  have h_rhs : arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (P i)) =
      arcFamilyPower (Measure.map boundaryValues (torusMeasure (d + 1))) p
        (fun i => expandedArc (a i) (t i) 1) (fun i w => MvPolynomial.eval w (Q i)) := by
    unfold arcFamilyPower
    have h_meas_fn : ∀ (d₀ : ℕ) (R : Fin N → MvPolynomial (Fin d₀) ℂ),
        Measurable (fun w : Fin d₀ → ℂ =>
          ∫⁻ x : Circle1, (∑ i : Fin N, (expandedArc (a i) (t i) 1).indicator
            (fun _ => ‖MvPolynomial.eval w (R i)‖ₑ ^ 2) x) ^ (p / 2) ∂haar1) := by
      intro d₀ R
      have : SFinite haar1 := inferInstance
      refine Measurable.lintegral_prod_left ?_
      classical
      refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
      have hm1 : MeasurableSet {q : Circle1 × (Fin d₀ → ℂ) | q.1 ∈ expandedArc (a i) (t i) 1} :=
        (measurable_expandedArc (a i) (t i) 1).preimage continuous_fst.measurable
      have hm2 : Measurable (fun q : Circle1 × (Fin d₀ → ℂ) => ‖MvPolynomial.eval q.2 (R i)‖ₑ ^ 2) :=
        (((mvPoly_eval_continuous (R i)).measurable.comp continuous_snd.measurable).eNorm).pow_const 2
      simpa only [Set.indicator] using Measurable.ite hm1 hm2 measurable_const
    rw [lintegral_map (h_meas_fn d P) (measurable_boundaryValues d)]
    rw [lintegral_map (h_meas_fn (d + 1) Q) (measurable_boundaryValues (d + 1))]
    have h_mp : Measure.map j_in_rem.removeNth (torusMeasure (d + 1)) = torusMeasure d :=
      (MeasureTheory.measurePreserving_snd.comp
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => haar1) j_in_rem)).map_eq
    have h_bv_eq : ∀ (u : Torus (d + 1)) (i : Fin N),
        MvPolynomial.eval (boundaryValues u) (Q i) =
          MvPolynomial.eval (boundaryValues (j_in_rem.removeNth u)) (P i) := by
      intro u i
      dsimp only [Q]
      rw [MvPolynomial.eval_rename]
      rfl
    have h_int_eq : (fun u : Torus (d + 1) =>
          ∫⁻ x : Circle1, (∑ i : Fin N, (expandedArc (a i) (t i) 1).indicator
            (fun _ => ‖MvPolynomial.eval (boundaryValues u) (Q i)‖ₑ ^ 2) x) ^ (p / 2) ∂haar1) =
        fun u => (fun v : Torus d => ∫⁻ x : Circle1, (∑ i : Fin N, (expandedArc (a i) (t i) 1).indicator
            (fun _ => ‖MvPolynomial.eval (boundaryValues v) (P i)‖ₑ ^ 2) x) ^ (p / 2) ∂haar1)
            (j_in_rem.removeNth u) := by
      ext u; simp_rw [h_bv_eq u]
    rw [h_int_eq, ← h_mp]
    have hm : Measurable (j_in_rem.removeNth : Torus (d + 1) → Torus d) :=
      (continuous_pi (fun i => continuous_apply (j_in_rem.succAbove i))).measurable
    exact lintegral_map ((h_meas_fn d P).comp (measurable_boundaryValues d)) hm
  have hv_eq : v = fun i w => MvPolynomial.eval w (P i) := funext hP
  change testPower p _ _ _ ≤ M * arcFamilyPower _ _ _ v
  rw [h_lhs, hv_eq, h_rhs]
  exact h_test

lemma tendsto_lim_zero_removeNth {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 2) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 2)))
    {W : Torus m → Fin (d + 2) → ℂ} {σ : ℕ → ℕ}
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (hlim : Filter.Tendsto (oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (j : Fin (d + 2)) :
    Filter.Tendsto (oneCoordinateTestPowerConstantTotal
      (Measure.map (fun x => j.removeNth (W x)) (torusMeasure m)) p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
  intro ε hε
  filter_upwards [hlim ε hε] with s hs
  exact (oneCoordinate_removeNth_le hp hd hΦ htrace j).trans hs

private lemma haar1_expandedArc_pos (a : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < haar1 (expandedArc a t 1) := by
  let u : ℝ := min t 1
  have hu_pos : 0 < u := lt_min ht zero_lt_one
  have hu_le_t : u ≤ t := min_le_left t 1
  have hu_le_one : u ≤ 1 := min_le_right t 1
  let K : ℕ := Nat.ceil (1 / u) + 1
  let S : Fin K → Set Circle1 := fun k =>
    (fun η : Circle1 => ((((k : ℝ) * u : ℝ) : Circle1) + η)) ⁻¹' expandedArc a t 1
  have hcover : (⋃ k : Fin K, S k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_preimage]
    let y : ℝ := arcRepresentative x
    have hy : (y : Circle1) = x := arcRepresentative_coe x
    let m_int : ℤ := Int.floor (a + u / 2 - y)
    have hm1 : (m_int : ℝ) ≤ a + u / 2 - y := Int.floor_le _
    have hm2 : a + u / 2 - y < (m_int : ℝ) + 1 := Int.lt_floor_add_one _
    have h_diff_nonneg : 0 ≤ (a + u / 2 - (y + m_int)) / u := div_nonneg (by linarith) hu_pos.le
    have h_diff_lt : (a + u / 2 - (y + m_int)) / u < (K : ℝ) := by
      have h_lt1 : a + u / 2 - (y + m_int) < 1 := by linarith
      have h_div_lt : (a + u / 2 - (y + m_int)) / u < 1 / u := (div_lt_div_iff_of_pos_right hu_pos).mpr h_lt1
      have h_ceil : 1 / u ≤ (Nat.ceil (1 / u) : ℝ) := Nat.le_ceil _
      have hK_gt : 1 / u < (K : ℝ) := by dsimp [K]; push_cast; linarith
      exact h_div_lt.trans hK_gt
    let k_nat : ℕ := Nat.floor ((a + u / 2 - (y + m_int)) / u)
    have hk_lt : k_nat < K := by
      have hk_le : (k_nat : ℝ) ≤ (a + u / 2 - (y + m_int)) / u := Nat.floor_le h_diff_nonneg
      exact_mod_cast hk_le.trans_lt h_diff_lt
    refine ⟨⟨k_nat, hk_lt⟩, y + (m_int : ℝ) + (k_nat : ℝ) * u, ?_, ?_⟩
    · have hk_le : (k_nat : ℝ) * u ≤ a + u / 2 - (y + m_int) :=
        (le_div_iff₀ hu_pos).mp (Nat.floor_le h_diff_nonneg)
      have hk_gt : a + u / 2 - (y + m_int) < ((k_nat : ℝ) + 1) * u :=
        (div_lt_iff₀ hu_pos).mp (Nat.lt_floor_add_one _)
      have h_min : min (1 * t) 1 = u := by rw [one_mul]
      rw [h_min]
      constructor <;> linarith
    · rw [← hy]
      have hm_zero : ((m_int : ℝ) : Circle1) = 0 := by
         rw [AddCircle.coe_eq_zero_iff]
         exact ⟨m_int, by simp [zsmul_eq_mul]⟩
      have hk_eq : (((⟨k_nat, hk_lt⟩ : Fin K) : ℝ) : ℝ) = (k_nat : ℝ) := rfl
      rw [hk_eq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hm_zero, add_zero, add_comm]
  have hmeas_eq : ∀ k : Fin K, haar1 (S k) = haar1 (expandedArc a t 1) := fun k =>
    measure_preimage_add haar1 _ _
  have h1 : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) * haar1 (expandedArc a t 1) := by
    calc (1 : ℝ≥0∞) = haar1 Set.univ := measure_univ.symm
      _ = haar1 (⋃ k : Fin K, S k) := by rw [hcover]
      _ ≤ ∑ k : Fin K, haar1 (S k) := measure_iUnion_fintype_le _ _
      _ = ∑ _k : Fin K, haar1 (expandedArc a t 1) := Finset.sum_congr rfl (fun k _ => hmeas_eq k)
      _ = (K : ℝ≥0∞) * haar1 (expandedArc a t 1) := by simp
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  rw [h0, mul_zero] at h1
  exact absurd h1 (by norm_num)

private lemma A1_of_lim_finite_step {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (hμ : ∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (hlim : ∃ s : ℝ, 0 < s ∧
      oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p s ≠ ⊤)
    (j : Fin (d + 1))
    (h_rem_bd : ∃ C_rem : ℝ≥0∞, C_rem ≠ ⊤ ∧ ∀ (N : ℕ) (S : Finset (Fin N)) (P : Fin N → MvPolynomial (Fin d) ℂ),
      ∫⁻ w : Fin (d + 1) → ℂ, (∑ i ∈ S, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2)
        ∂Measure.map W (torusMeasure m) ≤
      C_rem * ∫⁻ v : Torus d, (∑ i ∈ S, ‖MvPolynomial.eval (boundaryValues v) (P i)‖ₑ ^ 2) ^ (p / 2)
        ∂torusMeasure d) :
    oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤ := by
  let μ := Measure.map W (torusMeasure m)
  obtain ⟨C_rem, hC_rem_top, hC_rem⟩ := h_rem_bd
  obtain ⟨s, hs, hfin⟩ := hlim
  let s₀ : ℝ := min s (1 / 2)
  have hs₀_pos : 0 < s₀ := lt_min hs (by norm_num)
  have hs₀_le_half : s₀ ≤ 1 / 2 := min_le_right _ _
  have hs₀_le_one : s₀ ≤ 1 := hs₀_le_half.trans (by norm_num)
  have hAs₀_j : oneCoordinateTestPowerConstant μ p s₀ j ≠ ⊤ :=
    ne_top_of_le_ne_top hfin
      ((le_iSup (oneCoordinateTestPowerConstant μ p s₀) j).trans
        (oneCoordinateTestPowerConstantTotal_mono μ hp.le hμ (min_le_left _ _)))
  obtain ⟨M₀, hM₀_top, hM₀⟩ := discWindowTestBound_of_lt_top' μ j hAs₀_j
  let K : ℕ := Nat.ceil (1 / s₀) + 1
  have hK_ge : 2 ≤ K := by
    have : 2 ≤ 1 / s₀ := by rw [le_div_iff₀ hs₀_pos]; linarith
    have : 2 ≤ Nat.ceil (1 / s₀) := by exact_mod_cast this.trans (Nat.le_ceil _)
    omega
  let M_int : ℕ := Nat.ceil (2 / s₀) + 1
  have hM_le : 2 / (M_int : ℝ) ≤ s₀ := by
    have h1 : 2 / s₀ ≤ (Nat.ceil (2 / s₀) : ℝ) := Nat.le_ceil _
    have h2 : 2 / s₀ ≤ (M_int : ℝ) := h1.trans (by dsimp [M_int]; push_cast; linarith)
    rw [div_le_iff₀ (by dsimp [M_int]; positivity)]
    simpa only [mul_comm] using (div_le_iff₀ hs₀_pos).mp h2
  let J : Fin M_int → Set Circle1 := fun k =>
    expandedArc ((k : ℝ) / M_int + 1 / (2 * M_int)) (1 / M_int) 1
  have hJ_pos : ∀ k : Fin M_int, 0 < haar1 (J k) := fun k =>
    haar1_expandedArc_pos _ (by dsimp [J, M_int]; positivity)
  choose J_min _ hJ_min using Finset.exists_min_image Finset.univ (fun k : Fin M_int => haar1 (J k)) Finset.univ_nonempty
  have hJ_min_pos : 0 < haar1 (J J_min) := hJ_pos J_min
  have hJ_inv_top : (haar1 (J J_min))⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hJ_min_pos.ne'
  let C_in : ℝ≥0∞ := (M_int : ℝ≥0∞) ^ (p / 2) * (M_int : ℝ≥0∞) * C_rem * (haar1 (J J_min))⁻¹
  have hC_in_top : C_in ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)) (by simp))
        hC_rem_top) hJ_inv_top
  let C_out : ℝ≥0∞ := M₀ * (K : ℝ≥0∞) ^ (p / 2)
  have hC_out_top : C_out ≠ ⊤ :=
    ENNReal.mul_ne_top hM₀_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
  let C_big : ℝ≥0∞ := (3 : ℝ≥0∞) ^ (p / 2) * (M₀ + C_out + C_in)
  have hC_big_top : C_big ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hM₀_top, hC_out_top⟩, hC_in_top⟩)
  refine lt_top_of_discWindowTestBound μ j hC_big_top (fun N a t v ht hv => ?_)
  classical
  choose P hP using hv
  let small : Finset (Fin N) := Finset.univ.filter (fun i => t i ≤ s₀)
  let large : Finset (Fin N) := Finset.univ.filter (fun i => s₀ < t i)
  let e_sm := small.equivFin
  have h_small_bd : ∫⁻ w : Fin (d + 1) → ℂ, (∑ i ∈ small,
        ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ ≤
      M₀ * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun i => expandedArc (a i) (t i) 1) v := by
    have hb := hM₀ small.card (fun k => a (e_sm.symm k)) (fun k => t (e_sm.symm k))
      (fun k => v (e_sm.symm k))
      (fun k => ⟨(ht _).1, (Finset.mem_filter.mp (e_sm.symm k).2).2, (ht _).2.2⟩)
      (fun k => ⟨P (e_sm.symm k), hP (e_sm.symm k)⟩)
    have h_lhs_eq : testPower p μ (fun k => (fun x => x j) ⁻¹' discWindow (a (e_sm.symm k)) (t (e_sm.symm k)))
          (fun k x => v (e_sm.symm k) (j.removeNth x)) =
        ∫⁻ w : Fin (d + 1) → ℂ, (∑ i ∈ small, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ := by
      unfold testPower
      refine lintegral_congr (fun w => ?_)
      congr 1
      let F := fun i : Fin N => ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
        (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w
      exact (e_sm.symm.sum_comp (fun i : small => F i)).trans
        (Finset.sum_subtype small (fun _ => Iff.rfl) F).symm
    have h_rhs_le : arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun k => expandedArc (a (e_sm.symm k)) (t (e_sm.symm k)) 1) (fun k => v (e_sm.symm k)) ≤
        arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun i => expandedArc (a i) (t i) 1) v := by
      unfold arcFamilyPower
      refine lintegral_mono (fun u => lintegral_mono (fun η => ENNReal.rpow_le_rpow ?_ (by positivity)))
      simp only
      let F := fun i : Fin N => (expandedArc (a i) (t i) 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η
      exact ((e_sm.symm.sum_comp (fun i : small => F i)).trans
        (Finset.sum_subtype small (fun _ => Iff.rfl) F).symm).le.trans
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    rw [← h_lhs_eq]
    exact hb.trans (mul_le_mul' le_rfl h_rhs_le)
  let e_lg := large.equivFin
  let e_prod : Fin large.card × Fin K ≃ Fin (large.card * K) := finProdFinEquiv
  let step : Fin N → ℝ := fun i => (t i - s₀) / ((K - 1 : ℕ) : ℝ)
  let b : Fin N → Fin K → ℝ := fun i r => (a i - t i / 2 + s₀ / 2) + (r : ℝ) * step i
  have hb_sub : ∀ i ∈ large, ∀ r : Fin K, expandedArc (b i r) s₀ 1 ⊆ expandedArc (a i) (t i) 1 := by
    intro i hi r
    have hti_gt : s₀ < t i := (Finset.mem_filter.mp hi).2
    have hti_le : t i ≤ 1 := (ht i).2.2
    have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hK_ge
    have hstep_pos : 0 < step i := div_pos (sub_pos.mpr hti_gt) hK1_pos
    have hr_le : (r : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt r.isLt
    intro η hη
    rcases hη with ⟨x, hx, rfl⟩
    change x ∈ Set.Icc (b i r - min (1*s₀) 1 / 2) (b i r + min (1*s₀) 1 / 2) at hx
    rw [one_mul, min_eq_left hs₀_le_one] at hx
    refine ⟨x, ?_, rfl⟩
    rw [one_mul, min_eq_left hti_le]
    have h1 : a i - t i / 2 ≤ b i r - s₀ / 2 := by
      dsimp [b]; nlinarith [mul_nonneg (Nat.cast_nonneg (r : ℕ)) hstep_pos.le]
    have h2 : b i r + s₀ / 2 ≤ a i + t i / 2 := by
      dsimp [b, step]
      have h_rstep : (r : ℝ) * ((t i - s₀) / ((K - 1 : ℕ) : ℝ)) ≤ t i - s₀ := by
        calc (r : ℝ) * ((t i - s₀) / ((K - 1 : ℕ) : ℝ)) =
              (r : ℝ) / ((K - 1 : ℕ) : ℝ) * (t i - s₀) := by ring
          _ ≤ 1 * (t i - s₀) := mul_le_mul_of_nonneg_right ((div_le_one hK1_pos).mpr hr_le)
              (sub_nonneg.mpr hti_gt.le)
          _ = t i - s₀ := one_mul _
      linarith
    exact ⟨h1.trans hx.1, hx.2.trans h2⟩
  have h_outer_cover : ∀ w : Fin (d + 1) → ℂ, w ∈ closedPolydisc (d + 1) → 1 - s₀ < ‖w j‖ →
      ∀ i ∈ large, w j ∈ discWindow (a i) (t i) → ∃ r : Fin K, w j ∈ discWindow (b i r) s₀ := by
    intro w hw hw_out i hi hwi
    have hti_gt : s₀ < t i := (Finset.mem_filter.mp hi).2
    have hti_le : t i ≤ 1 := (ht i).2.2
    have hwj_le : ‖w j‖ ≤ 1 := hw j
    have h_pol := (mem_discWindow_iff hti_le hwj_le).mp hwi
    rcases h_pol.1 with ⟨x, hx, hx_eq⟩
    rw [one_mul, min_eq_left hti_le] at hx
    have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hK_ge
    have hstep_pos : 0 < step i := div_pos (sub_pos.mpr hti_gt) hK1_pos
    have hstep_le : step i ≤ s₀ := by
      dsimp [step]
      have hK1_ge : 1 / s₀ ≤ ((K - 1 : ℕ) : ℝ) := by
        have : (1 / s₀ : ℝ) ≤ (Nat.ceil (1 / s₀) : ℝ) := Nat.le_ceil _
        have hK_eq : K - 1 = Nat.ceil (1 / s₀) := by simp [K]
        rw [hK_eq]; exact this
      rw [div_le_iff₀ hK1_pos]
      calc t i - s₀ ≤ 1 := by linarith
        _ = s₀ * (1 / s₀) := by field_simp [hs₀_pos.ne']
        _ ≤ s₀ * ((K - 1 : ℕ) : ℝ) := by gcongr
    have hx_in_b : ∃ r : Fin K, x ∈ Set.Icc (b i r - s₀ / 2) (b i r + s₀ / 2) := by
      let L_pt : ℝ := a i - t i / 2
      by_cases h_left : x ≤ L_pt + s₀
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp [b]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨by linarith [hx.1], by dsimp [L_pt] at h_left; linarith⟩
      · by_cases h_right : L_pt + (t i - s₀) ≤ x
        · refine ⟨⟨K - 1, Nat.sub_lt (by omega) zero_lt_one⟩, ?_⟩
          dsimp [b, step]
          have hmul : (((K - 1 : ℕ) : ℝ)) * ((t i - s₀) / ((K - 1 : ℕ) : ℝ)) = t i - s₀ := by
            field_simp [hK1_pos.ne']
          rw [hmul]
          exact ⟨by dsimp [L_pt] at h_right; linarith, by linarith [hx.2]⟩
        · let idx : ℕ := Nat.floor ((x - L_pt) / step i)
          have h_idx_nonneg : 0 ≤ (x - L_pt) / step i := div_nonneg (by linarith [hx.1]) hstep_pos.le
          have h_idx_lt : idx < K - 1 := by
            have h_div_lt : (x - L_pt) / step i < ((K - 1 : ℕ) : ℝ) := by
              rw [div_lt_iff₀ hstep_pos]
              have hmul : ((K - 1 : ℕ) : ℝ) * step i = t i - s₀ := by
                dsimp [step]; field_simp [hK1_pos.ne']
              linarith
            exact_mod_cast (Nat.floor_le h_idx_nonneg).trans_lt h_div_lt
          refine ⟨⟨idx, h_idx_lt.trans (Nat.sub_lt (by omega) zero_lt_one)⟩, ?_⟩
          have h1 : (idx : ℝ) * step i ≤ x - L_pt := (le_div_iff₀ hstep_pos).mp (Nat.floor_le h_idx_nonneg)
          have h2 : x - L_pt < ((idx : ℝ) + 1) * step i := (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
          dsimp [b]
          dsimp [L_pt] at h1 h2
          exact ⟨by linarith, by nlinarith⟩
    rcases hx_in_b with ⟨r, hr⟩
    refine ⟨r, (mem_discWindow_iff hs₀_le_one hwj_le).mpr ⟨?_, ?_⟩⟩
    · rw [← hx_eq]
      refine ⟨x, ?_, rfl⟩
      rw [one_mul, min_eq_left hs₀_le_one]
      exact hr
    · change 1 - ‖w j‖ ≤ min (1 * s₀) 1
      rw [one_mul, min_eq_left hs₀_le_one]
      linarith
  have h_outer_bd : ∫⁻ w in {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖},
        (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ ≤
      C_out * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun i => expandedArc (a i) (t i) 1) v := by
    let M_n : ℕ := large.card * K
    let a_out : Fin M_n → ℝ := fun idx => b (e_lg.symm (e_prod.symm idx).1) (e_prod.symm idx).2
    let t_out : Fin M_n → ℝ := fun _ => s₀
    let v_out : Fin M_n → (Fin d → ℂ) → ℂ := fun idx => v (e_lg.symm (e_prod.symm idx).1)
    have h_test_out := hM₀ M_n a_out t_out v_out
      (fun _ => ⟨hs₀_pos, le_rfl, hs₀_le_one⟩)
      (fun k => ⟨P (e_lg.symm (e_prod.symm k).1), hP _⟩)
    have h_lhs_le : ∫⁻ w in {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖},
          (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ ≤
        testPower p μ (fun idx => (fun x => x j) ⁻¹' discWindow (a_out idx) (t_out idx))
          (fun idx x => v_out idx (j.removeNth x)) := by
      unfold testPower
      rw [← lintegral_indicator (measurableSet_lt measurable_const ((continuous_apply j : Continuous (fun w : Fin (d + 1) → ℂ => w j)).norm).measurable)]
      refine lintegral_mono_ae ?_
      filter_upwards [hμ] with w hw
      by_cases hw_out : 1 - s₀ < ‖w j‖
      · rw [Set.indicator_of_mem (show w ∈ {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖} from hw_out)]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        rw [← Equiv.sum_comp e_prod, Fintype.sum_prod_type]
        simp only [a_out, t_out, v_out, Equiv.symm_apply_apply]
        let F := fun i : Fin N => ∑ r : Fin K,
          ((fun x => x j) ⁻¹' discWindow (b i r) s₀).indicator (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w
        rw [(e_lg.symm.sum_comp (fun i : large => F i)).trans
          (Finset.sum_subtype large (fun _ => Iff.rfl) F).symm]
        unfold F
        refine Finset.sum_le_sum (fun i hi => ?_)
        by_cases hwi : w ∈ (fun x => x j) ⁻¹' discWindow (a i) (t i)
        · rw [Set.indicator_of_mem hwi]
          obtain ⟨r₀, hr₀⟩ := h_outer_cover w hw hw_out i hi hwi
          exact le_trans (by rw [Set.indicator_of_mem (show w ∈ (fun x => x j) ⁻¹' discWindow (b i r₀) s₀ from hr₀)])
            (Finset.single_le_sum (f := fun r : Fin K =>
              ((fun x => x j) ⁻¹' discWindow (b i r) s₀).indicator (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w)
              (fun _ _ => bot_le) (Finset.mem_univ r₀))
        · rw [Set.indicator_of_notMem hwi]; exact bot_le
      · rw [Set.indicator_of_notMem (show w ∉ {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖} from hw_out)]
        exact bot_le
    have h_rhs_le : arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun idx => expandedArc (a_out idx) (t_out idx) 1) v_out ≤
        (K : ℝ≥0∞) ^ (p / 2) * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun i => expandedArc (a i) (t i) 1) v := by
      unfold arcFamilyPower
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))]
      refine lintegral_mono (fun u => ?_)
      rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))]
      refine lintegral_mono (fun η => ?_)
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [← Equiv.sum_comp e_prod, Fintype.sum_prod_type]
      simp only [a_out, t_out, v_out, Equiv.symm_apply_apply]
      let F := fun i : Fin N => ∑ r : Fin K,
        (expandedArc (b i r) s₀ 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η
      rw [(e_lg.symm.sum_comp (fun i : large => F i)).trans
        (Finset.sum_subtype large (fun _ => Iff.rfl) F).symm, Finset.mul_sum]
      unfold F
      have h_sub_sum : ∑ i ∈ large, ∑ r : Fin K,
            (expandedArc (b i r) s₀ 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η ≤
          ∑ i ∈ large, (K : ℝ≥0∞) * (expandedArc (a i) (t i) 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        calc ∑ r : Fin K, (expandedArc (b i r) s₀ 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η
            ≤ ∑ _r : Fin K, (expandedArc (a i) (t i) 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η :=
                Finset.sum_le_sum (fun r _ => by
                  by_cases hη : η ∈ expandedArc (b i r) s₀ 1
                  · rw [Set.indicator_of_mem hη, Set.indicator_of_mem (hb_sub i hi r hη)]
                  · rw [Set.indicator_of_notMem hη]; exact bot_le)
          _ = (K : ℝ≥0∞) * (expandedArc (a i) (t i) 1).indicator (fun _ => ‖v i u‖ₑ ^ 2) η := by simp
      exact h_sub_sum.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    calc ∫⁻ w in {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖},
          (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ
        ≤ testPower p μ (fun idx => (fun x => x j) ⁻¹' discWindow (a_out idx) (t_out idx))
            (fun idx x => v_out idx (j.removeNth x)) := h_lhs_le
      _ ≤ M₀ * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun idx => expandedArc (a_out idx) (t_out idx) 1) v_out := h_test_out
      _ ≤ M₀ * ((K : ℝ≥0∞) ^ (p / 2) * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v) := by gcongr
      _ = C_out * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v := by dsimp [C_out]; ring
  have h_large_J : ∀ i ∈ large, ∃ k : Fin M_int, J k ⊆ expandedArc (a i) (t i) 1 := by
    intro i hi
    have hti_gt : s₀ < t i := (Finset.mem_filter.mp hi).2
    have hti_le : t i ≤ 1 := (ht i).2.2
    have hM_pos : (0 : ℝ) < (M_int : ℝ) := by dsimp [M_int]; positivity
    let L_pt : ℝ := a i - t i / 2
    let R_pt : ℝ := a i + t i / 2
    have h_len : 2 ≤ (M_int : ℝ) * t i := by
      have := mul_le_mul_of_nonneg_left hM_le hM_pos.le
      have h1 : 2 = (M_int : ℝ) * (2 / (M_int : ℝ)) := by field_simp [hM_pos.ne']
      linarith [mul_lt_mul_of_pos_left hti_gt hM_pos]
    let m_z : ℤ := Int.ceil ((M_int : ℝ) * L_pt)
    have hm_lo : (M_int : ℝ) * L_pt ≤ (m_z : ℝ) := Int.le_ceil _
    have hm_hi : (m_z : ℝ) + 1 ≤ (M_int : ℝ) * R_pt := by
      have : (m_z : ℝ) < (M_int : ℝ) * L_pt + 1 := Int.ceil_lt_add_one _
      dsimp [L_pt, R_pt] at *; linarith
    let q_z : ℤ := m_z / (M_int : ℤ)
    let r_z : ℤ := m_z % (M_int : ℤ)
    have hr_nonneg : 0 ≤ r_z := Int.emod_nonneg m_z (by exact_mod_cast hM_pos.ne')
    have hr_lt : r_z < (M_int : ℤ) := Int.emod_lt_of_pos m_z (by exact_mod_cast hM_pos)
    let k : Fin M_int := ⟨r_z.toNat, by omega⟩
    have hk_cast : (k : ℝ) = (r_z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hr_nonneg
    have hm_eq : (m_z : ℝ) = (q_z : ℝ) * (M_int : ℝ) + (k : ℝ) := by
      have h_r : ((m_z : ℤ) : ℝ) = (q_z : ℝ) * (M_int : ℝ) + (r_z : ℝ) := by
        have : m_z = (M_int : ℤ) * q_z + r_z := (Int.mul_ediv_add_emod m_z (M_int : ℤ)).symm
        calc (m_z : ℝ) = ((M_int : ℤ) * q_z + r_z : ℤ) := by exact_mod_cast this
          _ = (q_z : ℝ) * (M_int : ℝ) + (r_z : ℝ) := by push_cast; ring
      rw [h_r, hk_cast]
    refine ⟨k, ?_⟩
    intro η hη
    rcases hη with ⟨x, hx, rfl⟩
    have hM_inv_le : (1 : ℝ) / M_int ≤ 1 := by
      rw [div_le_one hM_pos]; exact_mod_cast Nat.le_add_left 1 (Nat.ceil (2 / s₀))
    change x ∈ Set.Icc
      ((k : ℝ) / M_int + 1 / (2 * M_int) - min (1 * (1 / (M_int : ℝ))) 1 / 2)
      ((k : ℝ) / M_int + 1 / (2 * M_int) + min (1 * (1 / (M_int : ℝ))) 1 / 2) at hx
    rw [one_mul, min_eq_left hM_inv_le] at hx
    refine ⟨x + (q_z : ℝ), ?_, ?_⟩
    · rw [one_mul, min_eq_left hti_le]
      have he : (1 : ℝ) / (2 * (M_int : ℝ)) = (1 / (M_int : ℝ)) / 2 := by ring
      rw [he] at hx
      have h1 : (k : ℝ) / (M_int : ℝ) ≤ x := by linarith [hx.1]
      have h2 : x ≤ (k : ℝ) / (M_int : ℝ) + 1 / (M_int : ℝ) := by linarith [hx.2]
      have h3 : L_pt ≤ (m_z : ℝ) / (M_int : ℝ) := (le_div_iff₀ hM_pos).mpr (by linarith)
      have h4 : ((m_z : ℝ) + 1) / (M_int : ℝ) ≤ R_pt := (div_le_iff₀ hM_pos).mpr (by linarith)
      have h_mq : (m_z : ℝ) / (M_int : ℝ) = (q_z : ℝ) + (k : ℝ) / (M_int : ℝ) := by
        rw [hm_eq]; field_simp [hM_pos.ne']
      rw [add_div, h_mq] at h4
      dsimp [L_pt, R_pt] at h3 h4
      constructor <;> linarith
    · have hq_zero : ((q_z : ℝ) : Circle1) = 0 := by
        rw [AddCircle.coe_eq_zero_iff]
        exact ⟨q_z, by simp [zsmul_eq_mul]⟩
      rw [AddCircle.coe_add, hq_zero, add_zero]
  let I_k : Fin M_int → Finset (Fin N) := fun k => large.filter (fun i => J k ⊆ expandedArc (a i) (t i) 1)
  have h_inner_bd : ∫⁻ w in {w : Fin (d + 1) → ℂ | ‖w j‖ ≤ 1 - s₀},
        (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ ≤
      C_in * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun i => expandedArc (a i) (t i) 1) v := by
    have h_pt_k : ∀ w : Fin (d + 1) → ℂ,
        (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ≤
        (M_int : ℝ≥0∞) ^ (p / 2) * ∑ k : Fin M_int,
          (∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2) := by
      intro w
      have h_sum_le : ∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w ≤
          ∑ k : Fin M_int, ∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2 := by
        have h1 : ∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
              (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w ≤
            ∑ i ∈ large, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2 :=
          Finset.sum_le_sum (fun i _ => by
            have := Set.indicator_le_self ((fun x => x j) ⁻¹' discWindow (a i) (t i))
              (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w
            simpa only [hP i] using this)
        refine h1.trans ?_
        let F := fun i : Fin N => ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2
        change (∑ i ∈ large, F i) ≤ ∑ k : Fin M_int, ∑ i ∈ I_k k, F i
        simp only [I_k, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun i hi => ?_)
        obtain ⟨k, hk⟩ := h_large_J i hi
        exact (le_of_eq (if_pos hk).symm).trans
          (Finset.single_le_sum (f := fun k => if J k ⊆ expandedArc (a i) (t i) 1 then F i else 0)
            (fun _ _ => zero_le) (Finset.mem_univ k))
      have h_pow := ENNReal.rpow_le_rpow h_sum_le (show 0 ≤ p / 2 by positivity)
      have h_fin := fin_sum_rpow_le (n := M_int) (q := p / 2) (by positivity)
        (fun k : Fin M_int => ∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2)
      exact h_pow.trans (h_fin.trans_eq (by push_cast; rfl))
    have h_meas_Ik : ∀ k : Fin M_int, Measurable (fun w : Fin (d + 1) → ℂ =>
        (∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2)) := fun k =>
      (Finset.measurable_sum _ fun i _ => (((mvPoly_eval_continuous (P i)).measurable.comp
        (continuous_pi fun a => continuous_apply (j.succAbove a)).measurable).eNorm).pow_const 2).pow_const _
    have h_bv_k : ∀ k : Fin M_int,
        ∫⁻ u : Torus d, (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure d ≤
          (haar1 (J J_min))⁻¹ * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v := by
      intro k
      have h_int_J : haar1 (J k) * ∫⁻ u : Torus d,
            (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure d ≤
          arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v := by
        have h_swap : haar1 (J k) * ∫⁻ u : Torus d,
              (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure d =
            ∫⁻ u : Torus d, ∫⁻ _η in J k,
              (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂haar1 ∂torusMeasure d := by
          simp_rw [setLIntegral_const, lintegral_mul_const' _ _ (measure_ne_top haar1 _), mul_comm]
        rw [h_swap]
        unfold arcFamilyPower
        rw [lintegral_map _ (measurable_boundaryValues d)]
        · refine lintegral_mono (fun u => ?_)
          refine (setLIntegral_mono' (measurable_expandedArc _ _ _) (fun η hη => ?_)).trans
            (setLIntegral_le_lintegral _ _ )
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc ∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2
              = ∑ i ∈ I_k k, (expandedArc (a i) (t i) 1).indicator
                  (fun _ => ‖v i (boundaryValues u)‖ₑ ^ 2) η := by
                  refine Finset.sum_congr rfl (fun i hi => ?_)
                  rw [Set.indicator_of_mem ((Finset.mem_filter.mp hi).2 hη), hP i]
            _ ≤ ∑ i : Fin N, (expandedArc (a i) (t i) 1).indicator
                  (fun _ => ‖v i (boundaryValues u)‖ₑ ^ 2) η :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _ |>.trans (Finset.subset_univ _))
        · have : SFinite haar1 := inferInstance
          refine Measurable.lintegral_prod_left ?_
          refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
          have hm1 : MeasurableSet {q : Circle1 × (Fin d → ℂ) | q.1 ∈ expandedArc (a i) (t i) 1} :=
            (measurable_expandedArc (a i) (t i) 1).preimage continuous_fst.measurable
          have hm2 : Measurable (fun q : Circle1 × (Fin d → ℂ) => ‖v i q.2‖ₑ ^ 2) := by
            have : (fun q : Circle1 × (Fin d → ℂ) => ‖v i q.2‖ₑ ^ 2) =
                fun q => ‖MvPolynomial.eval q.2 (P i)‖ₑ ^ 2 := funext fun q => by rw [hP i]
            rw [this]
            exact (((mvPoly_eval_continuous (P i)).measurable.comp continuous_snd.measurable).eNorm).pow_const 2
          simpa only [Set.indicator] using Measurable.ite hm1 hm2 measurable_const
      have hJ_min_le : haar1 (J J_min) ≤ haar1 (J k) := hJ_min k (Finset.mem_univ k)
      have h1 : haar1 (J J_min) * ∫⁻ u : Torus d,
            (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure d ≤
          arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v :=
        (mul_le_mul' hJ_min_le le_rfl).trans h_int_J
      rw [ENNReal.mul_le_iff_le_inv hJ_min_pos.ne' (measure_ne_top haar1 _)] at h1
      exact h1
    calc ∫⁻ w in {w : Fin (d + 1) → ℂ | ‖w j‖ ≤ 1 - s₀},
          (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ
        ≤ ∫⁻ w : Fin (d + 1) → ℂ, (M_int : ℝ≥0∞) ^ (p / 2) * ∑ k : Fin M_int,
            (∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2) ∂μ :=
            (setLIntegral_le_lintegral _ _).trans (lintegral_mono h_pt_k)
      _ = (M_int : ℝ≥0∞) ^ (p / 2) * ∑ k : Fin M_int, ∫⁻ w : Fin (d + 1) → ℂ,
            (∑ i ∈ I_k k, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2) ∂μ := by
          rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))]
          congr 1; exact lintegral_finsetSum' _ (fun k _ => (h_meas_Ik k).aemeasurable)
      _ ≤ (M_int : ℝ≥0∞) ^ (p / 2) * ∑ k : Fin M_int,
            (C_rem * ∫⁻ u : Torus d, (∑ i ∈ I_k k, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure d) := by
          gcongr with k; exact hC_rem N (I_k k) P
      _ ≤ (M_int : ℝ≥0∞) ^ (p / 2) * ∑ _k : Fin M_int,
            (C_rem * ((haar1 (J J_min))⁻¹ * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
              (fun i => expandedArc (a i) (t i) 1) v)) := by
          gcongr with k; exact h_bv_k k
      _ = C_in * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_in]
          ring
  have h_meas_set : ∀ (S_idx : Finset (Fin N)), Measurable (fun w : Fin (d + 1) → ℂ =>
      (∑ i ∈ S_idx, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
        (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2)) := by
    intro S_idx
    refine Measurable.pow_const (Finset.measurable_sum _ fun i _ => ?_) _
    have hm_v : Measurable (fun y : Fin (d + 1) → ℂ => ‖v i (j.removeNth y)‖ₑ ^ 2) := by
      have h_fn : (fun y : Fin (d + 1) → ℂ => ‖v i (j.removeNth y)‖ₑ ^ 2) =
          fun y => ‖MvPolynomial.eval (j.removeNth y) (P i)‖ₑ ^ 2 := funext fun y => by rw [hP i]
      rw [h_fn]
      exact (((mvPoly_eval_continuous (P i)).measurable.comp
        (continuous_pi fun a => continuous_apply (j.succAbove a)).measurable).eNorm).pow_const 2
    have hm_s : MeasurableSet ((fun y : Fin (d + 1) → ℂ => y j) ⁻¹' discWindow (a i) (t i)) := by
      have h_eq : discWindow (a i) (t i) =
          {z : ℂ | ‖z‖ ≤ 1} ∩ (fun z : ℂ => (discAngle z, ‖z‖)) ⁻¹' polarWindow (a i) (t i) 1 := by
        ext z; constructor
        · intro hz
          rcases hz with ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩
          have hnorm : ‖(r : ℂ) * boundaryPoint θ‖ ≤ 1 := by
            rw [norm_mul, norm_boundaryPoint, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hr.1, (ht i).2.2])]
            exact hr.2
          exact ⟨hnorm, (mem_discWindow_iff (ht i).2.2 hnorm).mp ⟨⟨θ, r⟩, ⟨hθ, hr⟩, rfl⟩⟩
        · intro ⟨hz1, hz2⟩
          exact (mem_discWindow_iff (ht i).2.2 hz1).mpr hz2
      rw [h_eq]
      refine ((measurableSet_le continuous_norm.measurable measurable_const).inter
        ((measurable_polarWindow (a i) (t i) 1).preimage
          (measurable_discAngle.prodMk continuous_norm.measurable))).preimage (measurable_pi_apply j)
    exact hm_v.indicator hm_s
  let f_sm : (Fin (d + 1) → ℂ) → ℝ≥0∞ := fun w =>
    (∑ i ∈ small, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
      (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2)
  let f_out : (Fin (d + 1) → ℂ) → ℝ≥0∞ := {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖}.indicator (fun w =>
    (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
      (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2))
  let f_in : (Fin (d + 1) → ℂ) → ℝ≥0∞ := {w : Fin (d + 1) → ℂ | ‖w j‖ ≤ 1 - s₀}.indicator (fun w =>
    (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
      (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2))
  have hm_sm : Measurable f_sm := h_meas_set small
  have hm_out : Measurable f_out :=
    (h_meas_set large).indicator (measurableSet_lt measurable_const ((continuous_apply j : Continuous (fun w : Fin (d + 1) → ℂ => w j)).norm).measurable)
  have hm_in : Measurable f_in :=
    (h_meas_set large).indicator (measurableSet_le ((continuous_apply j : Continuous (fun w : Fin (d + 1) → ℂ => w j)).norm).measurable measurable_const)
  have h_pt3 : ∀ w : Fin (d + 1) → ℂ,
      (∑ i : Fin N, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
        (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ≤
      (3 : ℝ≥0∞) ^ (p / 2) * (f_sm w + f_out w + f_in w) := by
    intro w
    let term3 : Fin 3 → ℝ≥0∞ := fun idx => match idx with
      | 0 => ∑ i ∈ small, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w
      | 1 => {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖}.indicator (fun w =>
          ∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) w
      | 2 => {w : Fin (d + 1) → ℂ | ‖w j‖ ≤ 1 - s₀}.indicator (fun w =>
          ∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
            (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) w
    have h_sum_split : ∑ i : Fin N, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w =
        ∑ k : Fin 3, term3 k := by
      rw [Fin.sum_univ_three]
      have h_part : ∀ (g : Fin N → ℝ≥0∞), ∑ i : Fin N, g i = (∑ i ∈ small, g i) + ∑ i ∈ large, g i := by
        intro g
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t i ≤ s₀)]
        congr 2; ext i; simp [large, not_le]
      rw [h_part]
      by_cases hwo : 1 - s₀ < ‖w j‖
      · have hwi : ¬ ‖w j‖ ≤ 1 - s₀ := not_le.mpr hwo
        simp [term3, Set.indicator, hwo, hwi]
      · have hwi : ‖w j‖ ≤ 1 - s₀ := not_lt.mp hwo
        simp [term3, Set.indicator, hwo, hwi]
    rw [h_sum_split]
    have h_fin := fin_sum_rpow_le (n := 3) (q := p / 2) (by positivity) term3
    have h_t3_pow : (∑ k : Fin 3, term3 k ^ (p / 2)) = f_sm w + f_out w + f_in w := by
      rw [Fin.sum_univ_three]
      by_cases hwo : 1 - s₀ < ‖w j‖
      · have hwi : ¬ ‖w j‖ ≤ 1 - s₀ := not_le.mpr hwo
        simp [term3, f_sm, f_out, f_in, Set.indicator, hwo, hwi,
          ENNReal.zero_rpow_of_pos (half_pos hp), add_assoc]
      · have hwi : ‖w j‖ ≤ 1 - s₀ := not_lt.mp hwo
        simp [term3, f_sm, f_out, f_in, Set.indicator, hwo, hwi,
          ENNReal.zero_rpow_of_pos (half_pos hp), add_assoc]
    exact h_fin.trans_eq (by push_cast; rw [h_t3_pow])
  calc testPower p μ (fun i => (fun x => x j) ⁻¹' discWindow (a i) (t i)) (fun i x => v i (j.removeNth x))
      ≤ ∫⁻ w : Fin (d + 1) → ℂ, (3 : ℝ≥0∞) ^ (p / 2) * (f_sm w + f_out w + f_in w) ∂μ := lintegral_mono h_pt3
    _ = (3 : ℝ≥0∞) ^ (p / 2) * ((∫⁻ w, f_sm w ∂μ) + (∫⁻ w, f_out w ∂μ) + ∫⁻ w, f_in w ∂μ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp))]
        congr 1
        calc
          _ = (∫⁻ w, f_sm w + f_out w ∂μ) + ∫⁻ w, f_in w ∂μ :=
            lintegral_add_right' _ hm_in.aemeasurable
          _ = _ := by rw [lintegral_add_right' _ hm_out.aemeasurable]
    _ = (3 : ℝ≥0∞) ^ (p / 2) * ((∫⁻ w, f_sm w ∂μ) +
          (∫⁻ w in {w : Fin (d + 1) → ℂ | 1 - s₀ < ‖w j‖},
            (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
              (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ) +
          (∫⁻ w in {w : Fin (d + 1) → ℂ | ‖w j‖ ≤ 1 - s₀},
            (∑ i ∈ large, ((fun x => x j) ⁻¹' discWindow (a i) (t i)).indicator
              (fun x => ‖v i (j.removeNth x)‖ₑ ^ 2) w) ^ (p / 2) ∂μ)) := by
        dsimp only [f_out, f_in]
        rw [lintegral_indicator (measurableSet_lt measurable_const ((continuous_apply j : Continuous (fun w : Fin (d + 1) → ℂ => w j)).norm).measurable),
          lintegral_indicator (measurableSet_le ((continuous_apply j : Continuous (fun w : Fin (d + 1) → ℂ => w j)).norm).measurable measurable_const)]
    _ ≤ (3 : ℝ≥0∞) ^ (p / 2) * (M₀ * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v +
          C_out * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v +
          C_in * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
            (fun i => expandedArc (a i) (t i) 1) v) := by
        gcongr
    _ = C_big * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
          (fun i => expandedArc (a i) (t i) 1) v := by
        dsimp [C_big]; ring

lemma A1_of_lim_finite : ∀ (d m : ℕ) {p : ℝ} (_hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (_hd : DifferentiableOn ℂ Φ (polydisc m))
    (_hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ}
    (_hσ : Filter.Tendsto σ Filter.atTop Filter.atTop)
    (_htrace : ∀ᵐ u ∂torusMeasure m,
      Filter.Tendsto (fun n => Φ (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W u)))
    (_hμ : ∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1))
    (_hlim : ∃ s : ℝ, 0 < s ∧
      oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p s ≠ ⊤),
    oneCoordinateTestPowerConstantTotal (Measure.map W (torusMeasure m)) p 1 ≠ ⊤ := by
  intro d
  induction d with
  | zero =>
    intro m p hp Φ hd hΦ W σ hσ htrace hμ hlim
    have h_each : ∀ j : Fin 1, oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤ := by
      intro j
      refine A1_of_lim_finite_step hp hd hΦ hσ htrace hμ hlim j ⟨1, ENNReal.one_ne_top, fun N S P => ?_⟩
      have h_prob_μ : IsProbabilityMeasure (Measure.map W (torusMeasure m)) :=
        (pushforward_for_holomorphic_tests hd hΦ hσ htrace).1
      have h_prob_t0 : IsProbabilityMeasure (torusMeasure 0) := inferInstance
      have h_eq0 : ∀ (x : Fin 0 → ℂ), x = 0 := fun x => by ext a; exact a.elim0
      have h1 : ∀ w : Fin 1 → ℂ,
          (∑ i ∈ S, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2) =
          (∑ i ∈ S, ‖MvPolynomial.eval 0 (P i)‖ₑ ^ 2) ^ (p / 2) := fun w => by rw [h_eq0 (j.removeNth w)]
      have h2 : ∀ u : Torus 0,
          (∑ i ∈ S, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) =
          (∑ i ∈ S, ‖MvPolynomial.eval 0 (P i)‖ₑ ^ 2) ^ (p / 2) := fun u => by rw [h_eq0 (boundaryValues u)]
      simp_rw [h1, h2]
      rw [lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one, one_mul]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1) Finset.univ_nonempty
    exact ne_top_of_le_ne_top (h_each j₀) (iSup_le (fun j => hj₀ j (Finset.mem_univ j)))
  | succ d' ih =>
    intro m p hp Φ hd hΦ W σ hσ htrace hμ hlim
    have h_each : ∀ j : Fin (d' + 2),
        oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1 j ≠ ⊤ := by
      intro j
      let Φ_rem : (Fin m → ℂ) → Fin (d' + 1) → ℂ := fun z => j.removeNth (Φ z)
      let W_rem : Torus m → Fin (d' + 1) → ℂ := fun x => j.removeNth (W x)
      have hd_rem : DifferentiableOn ℂ Φ_rem (polydisc m) :=
        (differentiable_pi.mpr (fun i => differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin (d' + 2) => ℂ)
          (j.succAbove i))).comp_differentiableOn hd
      have hΦ_rem : Set.MapsTo Φ_rem (polydisc m) (polydisc (d' + 1)) := fun z hz i => hΦ hz (j.succAbove i)
      have htrace_rem : ∀ᵐ u ∂torusMeasure m,
          Filter.Tendsto (fun n => Φ_rem (ray u (radii (σ n) : ℝ))) Filter.atTop (nhds (W_rem u)) := by
        filter_upwards [htrace] with u hu
        exact ((continuous_pi fun i => continuous_apply (j.succAbove i)).continuousAt.tendsto).comp hu
      have hμ_rem : ∀ᵐ w ∂Measure.map W_rem (torusMeasure m), w ∈ closedPolydisc (d' + 1) :=
        (pushforward_for_holomorphic_tests hd_rem hΦ_rem hσ htrace_rem).2.1
      have hlim_rem : ∃ s : ℝ, 0 < s ∧
          oneCoordinateTestPowerConstantTotal (Measure.map W_rem (torusMeasure m)) p s ≠ ⊤ := by
        obtain ⟨s, hs, hsf⟩ := hlim
        exact ⟨s, hs, ne_top_of_le_ne_top hsf (oneCoordinate_removeNth_le hp hd hΦ htrace j)⟩
      have hA1_rem := ih m hp hd_rem hΦ_rem hσ htrace_rem hμ_rem hlim_rem
      obtain ⟨C_rem, hC_rem_top, hC_rem⟩ :=
        boundedness_of_A1 hp hd_rem hΦ_rem hσ htrace_rem hμ_rem hA1_rem
      let K_pf : ℝ≥0∞ := khLow p * khHigh ⌈p / 2⌉₊
      let K_kh : ℝ≥0∞ := khLow p * khHigh ⌈p / 2⌉₊
      have hK_pf_top : K_pf ≠ ⊤ :=
        ENNReal.mul_ne_top (by unfold khLow; exact ENNReal.ofReal_ne_top) (by unfold khHigh; exact ENNReal.ofReal_ne_top)
      have hK_kh_top : K_kh ≠ ⊤ :=
        ENNReal.mul_ne_top (by unfold khLow; exact ENNReal.ofReal_ne_top) (by unfold khHigh; exact ENNReal.ofReal_ne_top)
      let C_tot : ℝ≥0∞ := K_pf * K_kh * C_rem * K_pf
      have hC_tot_top : C_tot ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK_pf_top hK_kh_top) hC_rem_top) hK_pf_top
      refine A1_of_lim_finite_step hp hd hΦ hσ htrace hμ hlim j ⟨C_tot, hC_tot_top, fun N S P => ?_⟩
      let e_S := S.equivFin
      let Q : Fin S.card → MvPolynomial (Fin (d' + 1)) ℂ := fun k => P (e_S.symm k)
      have h_id_trace : ∀ᵐ u ∂torusMeasure (d' + 1),
          Filter.Tendsto (fun n => id (ray u (radii n : ℝ))) Filter.atTop (nhds (boundaryValues u)) := by
        filter_upwards with u
        refine tendsto_pi_nhds.mpr (fun k => ?_)
        have h_lim_r : Filter.Tendsto (fun n : ℕ => ((radii n : ℝ) : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
          have h_r : Filter.Tendsto (fun n : ℕ => (radii n : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
            have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
              have h_add : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
              have h_eq : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
                  fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
                ext n; push_cast; ring
              rw [h_eq]; exact h_add
            have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
              tendsto_const_nhds.sub h0
            exact radii_tendsto
          exact Complex.continuous_ofReal.continuousAt.tendsto.comp h_r
        have : (fun n : ℕ => id (ray u (radii n : ℝ)) k) =
            fun n : ℕ => ((radii n : ℝ) : ℂ) * boundaryValues u k := by
          ext n; rfl
        rw [this]
        have h_mul := h_lim_r.mul (tendsto_const_nhds (x := boundaryValues u k))
        simpa only [one_mul] using h_mul
      have h_pf_rem := (vector_hardy_pushforward_closed_tests hp hd_rem hΦ_rem hσ htrace_rem
        (fun k v => MvPolynomial.eval v (Q k))
        (fun k => (mvPoly_eval_continuous (Q k)).continuousOn)
        (fun k => (mvPoly_eval_differentiable (Q k)).differentiableOn)).1
      have h_pf_id := (vector_hardy_pushforward_closed_tests (m := d' + 1) (d := d' + 1) hp
        differentiable_id.differentiableOn
        (fun z hz => hz) (Filter.tendsto_id) h_id_trace
        (fun k v => MvPolynomial.eval v (Q k))
        (fun k => (mvPoly_eval_continuous (Q k)).continuousOn)
        (fun k => (mvPoly_eval_differentiable (Q k)).differentiableOn)).2
      let J_lin : MvPolynomial (Fin (d' + 1)) ℂ →ₗ[ℂ] (Fin (d' + 1) → ℂ) → ℂ :=
        { toFun := fun f w => MvPolynomial.eval w f
          map_add' := fun f g => by ext w; simp
          map_smul' := fun c f => by ext w; simp }
      let L_lin : MvPolynomial (Fin (d' + 1)) ℂ →ₗ[ℂ] (Fin m → ℂ) → ℂ :=
        { toFun := fun f z => MvPolynomial.eval (Φ_rem z) f
          map_add' := fun f g => by ext z; simp
          map_smul' := fun c f => by ext z; simp }
      have h_rand := eq_rand (ι := Fin S.card) hp J_lin L_lin LinearMap.id C_rem
        (fun f => (mvPoly_eval_differentiable f).differentiableOn)
        (fun f => (mvPoly_eval_differentiable f).comp_differentiableOn hd_rem)
        (fun f => hC_rem f) Q
      have hW_meas : AEMeasurable W (torusMeasure m) := by
        refine aemeasurable_of_tendsto_metrizable_ae
          (f := fun n u => Φ (ray u (radii (σ n)).val)) Filter.atTop (fun n => ?_) htrace
        exact (hd.continuousOn.comp_continuous (continuous_ray_radius (radii (σ n)))
          (fun u => ray_maps u (show ((radii (σ n)).val : ℂ) ∈ unitDisc from by
            change ‖((radii (σ n)).val : ℂ)‖ < 1
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radii (σ n)).2.1]
            exact (radii (σ n)).2.2))).measurable.aemeasurable
      have h_rem_map : Measure.map W_rem (torusMeasure m) = Measure.map j.removeNth (Measure.map W (torusMeasure m)) := by
        rw [Measure.map_congr hW_meas.ae_eq_mk]
        have h1 : W_rem =ᵐ[torusMeasure m] fun x => j.removeNth (hW_meas.mk W x) :=
          hW_meas.ae_eq_mk.mono (fun x hx => congrArg j.removeNth hx)
        rw [Measure.map_congr h1]
        exact (Measure.map_map (continuous_pi fun i => continuous_apply (j.succAbove i)).measurable
          hW_meas.measurable_mk).symm
      have hsum (v : Fin (d' + 1) → ℂ) :
          ∑ k : Fin S.card, ‖MvPolynomial.eval v (Q k)‖ₑ ^ 2 =
            ∑ i ∈ S, ‖MvPolynomial.eval v (P i)‖ₑ ^ 2 := by
        calc
          _ = ∑ k : S, ‖MvPolynomial.eval v (P k)‖ₑ ^ 2 :=
            Fintype.sum_equiv e_S.symm _ _ (fun _ => rfl)
          _ = _ := (Finset.sum_subtype S (fun _ => Iff.rfl)
            (fun i => ‖MvPolynomial.eval v (P i)‖ₑ ^ 2)).symm
      let g := fun v : Fin (d' + 1) → ℂ =>
        (∑ i ∈ S, ‖MvPolynomial.eval v (P i)‖ₑ ^ 2) ^ (p / 2)
      have hg : Measurable g :=
        (Finset.measurable_sum _ fun i _ =>
          ((mvPoly_eval_continuous (P i)).measurable.eNorm).pow_const 2).pow_const _
      have hproj : Measurable (j.removeNth : (Fin (d' + 2) → ℂ) → Fin (d' + 1) → ℂ) :=
        (continuous_pi fun i => continuous_apply (j.succAbove i)).measurable
      have hvec : ∀ v : Fin (d' + 1) → ℂ,
          ‖WithLp.toLp 2 (fun k => MvPolynomial.eval v (Q k))‖ₑ ^ p = g v := by
        intro v
        rw [euclidean_enorm_power _ hp.le]
        change (∑ k : Fin S.card, ‖MvPolynomial.eval v (Q k)‖ₑ ^ 2) ^ (p / 2) = _
        rw [hsum]
      have h_lhs_eq : ∫⁻ w : Fin (d' + 2) → ℂ,
            (∑ i ∈ S, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2)
              ∂Measure.map W (torusMeasure m) =
          vectorPower (Measure.map W_rem (torusMeasure m)) p (fun v k => MvPolynomial.eval v (Q k)) := by
        rw [vectorPower_euclidean _ hp.le]
        simp only [hvec]
        rw [h_rem_map, lintegral_map hg hproj]
      have h_rhs_eq : vectorPower (Measure.map boundaryValues (torusMeasure (d' + 1))) p
            (fun v k => MvPolynomial.eval v (Q k)) =
          ∫⁻ u : Torus (d' + 1),
            (∑ i ∈ S, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure (d' + 1) := by
        rw [vectorPower_euclidean _ hp.le]
        simp only [hvec]
        exact lintegral_map hg (measurable_boundaryValues (d' + 1))

      calc ∫⁻ w : Fin (d' + 2) → ℂ, (∑ i ∈ S, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ₑ ^ 2) ^ (p / 2)
            ∂Measure.map W (torusMeasure m)
          = vectorPower (Measure.map W_rem (torusMeasure m)) p (fun v k => MvPolynomial.eval v (Q k)) := h_lhs_eq
        _ ≤ K_pf * vectorHardy p (fun k => (fun v => MvPolynomial.eval v (Q k)) ∘ Φ_rem) := h_pf_rem
        _ ≤ K_pf * (K_kh * C_rem * vectorHardy p (fun k v => MvPolynomial.eval v (Q k))) := by
            gcongr; exact h_rand
        _ ≤ K_pf * (K_kh * C_rem * (K_pf * vectorPower (Measure.map boundaryValues (torusMeasure (d' + 1))) p
              (fun v k => MvPolynomial.eval v (Q k)))) := by
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h_pf_id)
        _ = C_tot * ∫⁻ u : Torus (d' + 1),
              (∑ i ∈ S, ‖MvPolynomial.eval (boundaryValues u) (P i)‖ₑ ^ 2) ^ (p / 2) ∂torusMeasure (d' + 1) := by
            rw [h_rhs_eq]; dsimp [C_tot]; ring
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (oneCoordinateTestPowerConstant (Measure.map W (torusMeasure m)) p 1) Finset.univ_nonempty
    exact ne_top_of_le_ne_top (h_each j₀) (iSup_le (fun j => hj₀ j (Finset.mem_univ j)))

end

end PolydiscLean
