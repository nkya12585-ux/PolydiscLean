import PolydiscLean.MeasureEmbedding
import PolydiscLean.EuclideanMesh
import PolydiscLean.PointEval
import PolydiscLean.ArcMaximal
import PolydiscLean.PeakDecay
import PolydiscLean.WindowTail

open MeasureTheory Filter Finset Metric Set
open scoped ENNReal Topology ComplexConjugate
namespace PolydiscLean
noncomputable section

def oneCoordinateTestPowerConstantTotal {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) (p s : ℝ) : ℝ≥0∞ :=
  ⨆ j : Fin (d + 1), oneCoordinateTestPowerConstant μ p s j

theorem oneCoordinateTestPowerConstant_mono {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) {p : ℝ} (hp : 0 ≤ p)
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) (j : Fin (d + 1)) :
    Monotone (fun s => oneCoordinateTestPowerConstant μ p s j) := by
  intro s S hs
  dsimp only
  rw [oneCoordinateTestPowerConstant_eq_polar μ hp hμ j,
    oneCoordinateTestPowerConstant_eq_polar μ hp hμ j]
  exact polarTestConstant_mono μ _ _ _ _ _ p hs

theorem oneCoordinateTestPowerConstantTotal_mono {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) {p : ℝ} (hp : 0 ≤ p)
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) :
    Monotone (oneCoordinateTestPowerConstantTotal μ p) := by
  intro s S hs
  apply iSup_mono
  intro j
  exact oneCoordinateTestPowerConstant_mono μ hp hμ j hs

theorem circleArc_subset_expandedArc (a t : ℝ) (ht : t ≤ 1) :
    circleArc a t ⊆ expandedArc a t 1 := by
  intro u hu
  obtain ⟨y, hy, rfl⟩ := hu
  refine ⟨y, ?_, rfl⟩
  rw [one_mul, min_eq_left ht]
  exact ⟨hy.1.le, hy.2.le⟩

theorem arcFamilyPower_mono_sets {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {N : ℕ} {p : ℝ} (hp : 0 ≤ p) {S T : Fin N → Set Circle1} (hST : ∀ i, S i ⊆ T i)
    (v : Fin N → Y → ℂ) :
    arcFamilyPower ν p S v ≤ arcFamilyPower ν p T v := by
  unfold arcFamilyPower
  apply lintegral_mono; intro y
  apply lintegral_mono; intro x
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  by_cases hs : x ∈ S i
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hST i hs)]
  · rw [Set.indicator_of_notMem hs]
    exact zero_le

theorem ray_one_eq_boundaryValues {d : ℕ} (u : Torus d) :
    ray u 1 = boundaryValues u := by
  ext k
  simp [ray, boundaryValues]

theorem vectorHardy_le_boundary {d N : ℕ} {p : ℝ} (hp : 0 < p)
    (G : Fin N → (Fin (d + 1) → ℂ) → ℂ)
    (hc : ∀ i, ContinuousOn (G i) (closedPolydisc (d + 1)))
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc (d + 1))) :
    vectorHardy p G ≤ khLow p * khHigh ⌈p / 2⌉₊ *
      ∫⁻ u : Torus (d + 1), ‖WithLp.toLp 2 (fun i => G i (boundaryValues u))‖ₑ ^ p
        ∂torusMeasure (d + 1) := by
  let M : ℝ≥0∞ := Fintype.card (Fin N → Bool)
  have hnz : M ≠ 0 := by unfold M; positivity
  have hfin : M ≠ ∞ := by unfold M; finiteness
  have hn : p / 2 ≤ (⌈p / 2⌉₊ : ℝ) := Nat.le_ceil _
  have h1 := (hardy_kh hp _ hn hg).1
  have hbd (s : Fin N → Bool) :
      polyHardy p (mix G s) =
        ∫⁻ u : Torus (d + 1), ‖mix G s (ray u 1)‖ₑ ^ p ∂torusMeasure (d + 1) := by
    apply hardy_closed_boundary (mix_diff hg s) _ hp
    unfold mix walk signed
    apply continuousOn_finsetSum
    intro i _
    split
    · exact hc i
    · exact (hc i).neg
  have h2 : ∑ s : Fin N → Bool, polyHardy p (mix G s) ≤
      khHigh ⌈p / 2⌉₊ * M *
        ∫⁻ u : Torus (d + 1), ‖WithLp.toLp 2 (fun i => G i (boundaryValues u))‖ₑ ^ p
          ∂torusMeasure (d + 1) := by
    simp_rw [hbd, ray_one_eq_boundaryValues]
    rw [← vectorPower_euclidean (torusMeasure (d + 1)) hp.le]
    have hkh := (kh_integral (torusMeasure (d + 1)) p hp _ hn
      (fun u i => G i (boundaryValues u)) (fun s => by
        have hcs : Continuous (fun u : Torus (d + 1) => mix G s (boundaryValues u)) := by
          unfold mix walk signed
          apply continuous_finsetSum
          intro i _
          split
          · exact (hc i).comp_continuous (continuous_pi fun j =>
              (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))
              (fun u j => (Circle.norm_coe _).le)
          · exact ((hc i).neg).comp_continuous (continuous_pi fun j =>
              (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))
              (fun u j => (Circle.norm_coe _).le)
        exact (hcs.measurable.eNorm.pow_const p).aemeasurable)).2
    simpa only [signPower, mix, walk, signed, Finset.sum_apply] using hkh
  have hab : M * vectorHardy p G ≤ M * (khLow p * khHigh ⌈p / 2⌉₊ *
      ∫⁻ u : Torus (d + 1), ‖WithLp.toLp 2 (fun i => G i (boundaryValues u))‖ₑ ^ p
        ∂torusMeasure (d + 1)) := by
    calc
      M * vectorHardy p G ≤ khLow p * ∑ s, polyHardy p (mix G s) := h1
      _ ≤ khLow p * (khHigh ⌈p / 2⌉₊ * M * _) := mul_le_mul' le_rfl h2
      _ = _ := by ac_rfl
  have q := mul_le_mul' (le_refl M⁻¹) hab
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hnz hfin, one_mul, one_mul] at q

theorem polynomialWindowPeak_boundary_integral {d N : ℕ} {p : ℝ} (hp : 0 < p)
    (j : Fin (d + 1)) (a t : Fin N → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    (L : ℕ) (P : Fin N → MvPolynomial (Fin d) ℂ) :
    (∫⁻ u : Torus (d + 1),
      ‖WithLp.toLp 2 (fun i => polynomialWindowPeak j (a i) (t i) L (P i) (boundaryValues u))‖ₑ ^ p
        ∂torusMeasure (d + 1)) =
      ∫⁻ z : Torus d × Circle1,
        ‖peakVector L a t (arcRepresentative z.2) 1
          (fun i => MvPolynomial.eval (boundaryValues z.1) (P i))‖ₑ ^ p
        ∂((torusMeasure d).prod haar1) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => Circle1) j)
      (torusMeasure (d + 1)) (haar1.prod (torusMeasure d)) :=
    measurePreserving_piFinSuccAbove (fun _ => haar1) j
  have hswap : MeasurePreserving (Prod.swap : Circle1 × Torus d → Torus d × Circle1)
      (haar1.prod (torusMeasure d)) ((torusMeasure d).prod haar1) :=
    Measure.measurePreserving_swap
  have hcomp := hswap.comp hmp
  let F : Torus d × Circle1 → ℝ≥0∞ := fun z =>
    ‖peakVector L a t (arcRepresentative z.2) 1
      (fun i => MvPolynomial.eval (boundaryValues z.1) (P i))‖ₑ ^ p
  have he (z : Torus d × Circle1) : F z =
      (∑ i : Fin N, ‖windowPeak (t i) (boundaryPoint (a i : Circle1))
        (boundaryPoint z.2) L * MvPolynomial.eval (boundaryValues z.1) (P i)‖ₑ ^ 2) ^ (p / 2) := by
    dsimp only [F]
    rw [euclidean_enorm_power _ hp.le]
    refine congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun i _ => ?_)
    simp only [peakVector, Complex.ofReal_one, one_mul, arcRepresentative_coe]
  have hmeasF : Measurable F := by
    have hF_eq : F = fun z : Torus d × Circle1 =>
        (∑ i : Fin N, ‖windowPeak (t i) (boundaryPoint (a i : Circle1))
          (boundaryPoint z.2) L * MvPolynomial.eval (boundaryValues z.1) (P i)‖ₑ ^ 2) ^ (p / 2) :=
      funext he
    rw [hF_eq]
    apply Measurable.pow_const
    apply Finset.measurable_sum; intro i _
    let pt : Torus d × Circle1 → Fin (d + 1) → ℂ :=
      fun z k => if k = 0 then boundaryPoint z.2 else 0
    have hpt_c : Continuous pt := continuous_pi fun k => by
      dsimp only [pt]
      split_ifs
      · exact (fourier (T := (1 : ℝ)) 1).continuous.comp continuous_snd
      · exact continuous_const
    have hcont1 : Continuous (fun z : Torus d × Circle1 =>
        windowPeak (t i) (boundaryPoint (a i : Circle1)) (boundaryPoint z.2) L) := by
      have hcw := polynomialWindowPeak_continuousOn (0 : Fin (d + 1)) (a := a i) (t := t i)
        (ht i).1 (ht i).2 L (1 : MvPolynomial (Fin d) ℂ)
      have hcomp_c := hcw.comp_continuous hpt_c (fun z k => by
        dsimp only [pt]; split_ifs
        · exact (Circle.norm_coe _).le
        · norm_num)
      convert hcomp_c using 1
      ext z; simp [polynomialWindowPeak, pt]
    have hcont2 : Continuous (fun z : Torus d × Circle1 =>
        MvPolynomial.eval (boundaryValues z.1) (P i)) :=
      (differentiable_mvPolynomial_eval (P i)).continuous.comp
        (continuous_pi fun k => (fourier (T := (1 : ℝ)) 1).continuous.comp
          ((continuous_apply k).comp continuous_fst))
    exact ((hcont1.mul hcont2).measurable.eNorm).pow_const 2
  rw [← hcomp.lintegral_comp hmeasF]
  apply lintegral_congr; intro u
  simp only [Function.comp_apply, F, peakVector]
  rw [euclidean_enorm_power _ hp.le, euclidean_enorm_power _ hp.le]
  refine congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun i _ => ?_)
  have h2 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j) u).swap.2 =
      u j := rfl
  have h1 : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j) u).swap.1 =
      j.removeNth u := rfl
  simp only [polynomialWindowPeak, h2, h1, Complex.ofReal_one, one_mul, arcRepresentative_coe]
  rfl

theorem necessity_bounded_of_poly_measure {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      ∀ (μ : Measure (Fin (d + 1) → ℂ)) [IsFiniteMeasure μ],
        (∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) →
        ∀ {C : ℝ≥0∞}, C ≠ ∞ →
          (∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
            (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ p ∂μ) ≤ C * polyHardy p (fun w => MvPolynomial.eval w Q)) →
          oneCoordinateTestPowerConstantTotal μ p 1 ≤ K * C := by
  set r : ℝ := min (1 / 2) (p / 2)
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hrp : r < p := (min_le_right _ _).trans_lt (half_lt_self hp)
  set L : ℕ := Nat.floor (1 / r) + 2
  have hL : 1 < (L : ℝ) * r := by
    have hlt : 1 / r < (L : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / r)
      dsimp only [L]
      push_cast
      linarith
    exact (div_lt_iff₀ hr).mp hlt
  obtain ⟨K_pin, hK_pin, H_pin⟩ := boundary_peak_pin (torusMeasure d) hr hrp hr1 L hL
  let K_kh := khLow p * khHigh ⌈p / 2⌉₊
  have hK_kh : K_kh ≠ ∞ := by unfold K_kh khLow khHigh; finiteness
  let C_win : ℝ≥0∞ := ENNReal.ofReal ((2 + Real.pi) ^ L) ^ p
  have hC_win : C_win ≠ ∞ := by unfold C_win; finiteness
  let K_tot : ℝ≥0∞ := C_win * K_kh * K_pin ^ (p / r)
  have hK_tot : K_tot ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC_win hK_kh)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_pin)
  refine ⟨K_tot, hK_tot, ?_⟩
  intro μ _ hμ_closed C hC hpoly
  apply iSup_le
  intro j
  refine iInf_le (fun M : {M : ℝ≥0∞ // DiscWindowTestBound μ
    ((torusMeasure d).map boundaryValues) (fun w => w j) j.removeNth
    (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P)
    p 1 M} => M.val) ⟨K_tot * C, ?_⟩
  intro N a t v hts hv
  choose P hP using hv
  have ht_pos : ∀ i, 0 < t i ∧ t i ≤ 1 := fun i => ⟨(hts i).1, (hts i).2.2⟩
  let G : Fin N → (Fin (d + 1) → ℂ) → ℂ :=
    fun i w => polynomialWindowPeak j (a i) (t i) L (P i) w
  have hcG (i : Fin N) : ContinuousOn (G i) (closedPolydisc (d + 1)) :=
    polynomialWindowPeak_continuousOn j (ht_pos i).1 (ht_pos i).2 L (P i)
  have hstep1 : testPower p μ (fun i => (fun w : Fin (d + 1) → ℂ => w j) ⁻¹'
        discWindow (a i) (t i)) (fun i w => v i (j.removeNth w)) ≤
      C_win * vectorPower μ p (fun w i => G i w) := by
    unfold testPower vectorPower variance
    rw [← lintegral_const_mul' _ _ hC_win]
    apply lintegral_mono_ae
    filter_upwards [hμ_closed] with w hw
    have hpt (i : Fin N) :
        ((fun w => w j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun w => ‖v i (j.removeNth w)‖ₑ ^ 2) w ≤
        ENNReal.ofReal ((2 + Real.pi) ^ L) ^ 2 * ‖G i w‖ₑ ^ 2 := by
      by_cases hw_mem : w j ∈ discWindow (a i) (t i)
      · rw [Set.indicator_of_mem (show w ∈ (fun w => w j) ⁻¹' discWindow (a i) (t i) from hw_mem)]
        have hch := discWindow_chord (ht_pos i).2 hw_mem
        have hpk := peak_lower (ht_pos i).1 (ht_pos i).2 (show 0 < 1 + Real.pi by positivity)
          (Circle.norm_coe _) (hw j) hch L
        have hpk1 : 1 ≤ (2 + Real.pi) ^ L *
            ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) (w j) L‖ := by
          have e1 : 1 + (1 + Real.pi) = 2 + Real.pi := by ring
          rw [e1, one_div, inv_pow] at hpk
          exact (inv_le_iff_one_le_mul₀' (by positivity)).mp hpk
        have hnorm : ‖v i (j.removeNth w)‖ ≤ (2 + Real.pi) ^ L * ‖G i w‖ := by
          have hvP : v i (j.removeNth w) = MvPolynomial.eval (j.removeNth w) (P i) := by
            rw [hP i]
          simp only [G, polynomialWindowPeak, ← hvP, norm_mul]
          calc
            ‖v i (j.removeNth w)‖ ≤
                ((2 + Real.pi) ^ L * ‖windowPeak (t i) (boundaryPoint (a i : Circle1)) (w j) L‖) *
                  ‖v i (j.removeNth w)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hpk1
            _ = _ := by ring
        have he := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
        rw [ENNReal.ofReal_pow (norm_nonneg _), mul_pow, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ofReal_norm] at he
        exact he
      · rw [Set.indicator_of_notMem
          (show w ∉ (fun w => w j) ⁻¹' discWindow (a i) (t i) from hw_mem)]
        exact zero_le
    calc
      (∑ i, ((fun w => w j) ⁻¹' discWindow (a i) (t i)).indicator
          (fun w => ‖v i (j.removeNth w)‖ₑ ^ 2) w) ^ (p / 2)
        ≤ (∑ i, ENNReal.ofReal ((2 + Real.pi) ^ L) ^ 2 * ‖G i w‖ₑ ^ 2) ^ (p / 2) :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
      _ = C_win * (∑ i, ‖G i w‖ₑ ^ 2) ^ (p / 2) := by
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          congr 1
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
            show (2 : ℝ) * (p / 2) = p by ring]
      _ = C_win * ENNReal.ofReal (∑ i, ‖G i w‖ ^ 2) ^ (p / 2) := by
          congr 2
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hstep2 : vectorPower μ p (fun w i => G i w) ≤ K_kh * C *
      vectorPower (torusMeasure (d + 1)) p (fun u i => G i (boundaryValues u)) :=
    polynomial_measure_embedding_vector_bound μ hμ_closed hp hC hpoly G hcG
      (fun i => polynomialWindowPeak_uniform_mvPoly j (ht_pos i).1 (ht_pos i).2 L (P i))
  have hstep3 : vectorPower (torusMeasure (d + 1)) p (fun u i => G i (boundaryValues u)) ≤
      K_pin ^ (p / r) * arcFamilyPower ((torusMeasure d).map boundaryValues) p
        (fun i => expandedArc (a i) (t i) 1) v := by
    rw [vectorPower_euclidean _ hp.le]
    simp only [G]
    rw [polynomialWindowPeak_boundary_integral hp j a t ht_pos L P]
    have hpin := H_pin N a t (fun i u => MvPolynomial.eval (boundaryValues u) (P i))
      ht_pos (fun i => (differentiable_mvPolynomial_eval (P i)).continuous.measurable.comp
        (measurable_boundaryValues d))
    have hpin_p := ENNReal.rpow_le_rpow hpin (show 0 ≤ p / r by positivity)
    rw [← ENNReal.rpow_mul, show (r / p) * (p / r) = 1 by field_simp, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, show (r / p) * (p / r) = 1 by field_simp, ENNReal.rpow_one] at hpin_p
    have harc_eq : arcFamilyPower (torusMeasure d) p (fun i => circleArc (a i) (t i))
          (fun i u => MvPolynomial.eval (boundaryValues u) (P i)) =
        arcFamilyPower ((torusMeasure d).map boundaryValues) p
          (fun i => circleArc (a i) (t i)) v := by
      unfold arcFamilyPower
      rw [lintegral_map _ (measurable_boundaryValues d)]
      · apply lintegral_congr; intro u
        apply lintegral_congr; intro x
        refine congrArg (· ^ (p / 2)) (Finset.sum_congr rfl fun i _ => ?_)
        rw [hP i]
      · apply Measurable.lintegral_prod_left
        apply Measurable.pow_const
        apply Finset.measurable_sum; intro i _
        have hS : MeasurableSet (Prod.fst ⁻¹' circleArc (a i) (t i) : Set (Circle1 × (Fin d → ℂ))) :=
          measurable_fst (measurable_circleArc (a i) (t i))
        have heq : (fun q : Circle1 × (Fin d → ℂ) =>
            (circleArc (a i) (t i)).indicator (fun _ => ‖v i q.2‖ₑ ^ 2) q.1) =
            (Prod.fst ⁻¹' circleArc (a i) (t i)).indicator (fun q => ‖v i q.2‖ₑ ^ 2) := by
          ext q; by_cases hq : q.1 ∈ circleArc (a i) (t i) <;> simp [hq]
        rw [heq]
        have hv_meas : Measurable (v i) := by
          rw [hP i]; exact (differentiable_mvPolynomial_eval (P i)).continuous.measurable
        exact ((hv_meas.comp measurable_snd).eNorm.pow_const 2).indicator hS
    rw [harc_eq] at hpin_p
    have harc_mono := arcFamilyPower_mono_sets ((torusMeasure d).map boundaryValues) hp.le
      (fun i => circleArc_subset_expandedArc (a i) (t i) (ht_pos i).2) v
    exact hpin_p.trans (mul_le_mul' le_rfl harc_mono)
  calc
    testPower p μ (fun i => (fun w => w j) ⁻¹' discWindow (a i) (t i))
        (fun i w => v i (j.removeNth w))
      ≤ C_win * ((K_kh * C) * (K_pin ^ (p / r) *
          arcFamilyPower ((torusMeasure d).map boundaryValues) p
            (fun i => expandedArc (a i) (t i) 1) v)) :=
        hstep1.trans (mul_le_mul' le_rfl (hstep2.trans (mul_le_mul' le_rfl hstep3)))
    _ = K_tot * C *
          arcFamilyPower ((torusMeasure d).map boundaryValues) p
            (fun i => expandedArc (a i) (t i) 1) v := by
        unfold K_tot; ring

theorem necessity_bounded_of_poly {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : Set.MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w Q)) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
      oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p 1 ≤ K * C := by
  let μ := (torusMeasure m).map W
  obtain ⟨hprob, hμ, hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨K, hK, hmeasure⟩ := necessity_bounded_of_poly_measure (d := d) hp
  refine ⟨K, hK, @hmeasure μ hfinite hμ C hC (fun Q => ?_)⟩
  let f : (Fin (d + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w Q
  have hf : Differentiable ℂ f := differentiable_mvPolynomial_eval Q
  change (∫⁻ w, ‖f w‖ₑ ^ p ∂μ) ≤ C * polyHardy p f
  rw [← hpush p hp f hf.continuous hf.differentiableOn]
  exact hpoly Q

theorem polyHardy_dilation_le {m : ℕ} {p ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (g : (Fin m → ℂ) → ℂ) :
    polyHardy p (fun z => g ((ρ : ℂ) • z)) ≤ polyHardy p g := by
  apply iSup_le; intro r
  have hmem : ρ * r.val ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hρ0 r.property.1, (mul_le_of_le_one_left r.property.1.le hρ1).trans_lt r.property.2⟩
  let r' : Radius := ⟨ρ * r.val, hmem⟩
  have hray : ∀ u : Torus m, (ρ : ℂ) • ray u r.val = ray u r'.val := by
    intro u; ext k
    change (ρ : ℂ) * ((r.val : ℂ) * boundaryPoint (u k)) =
      ((ρ * r.val : ℝ) : ℂ) * boundaryPoint (u k)
    push_cast; ring
  have hcongr : (∫⁻ u : Torus m, ‖g ((ρ : ℂ) • ray u r.val)‖ₑ ^ p ∂torusMeasure m) =
      ∫⁻ u : Torus m, ‖g (ray u r'.val)‖ₑ ^ p ∂torusMeasure m :=
    lintegral_congr fun u => by rw [hray u]
  exact hcongr.le.trans (le_iSup (fun s : Radius =>
    ∫⁻ u : Torus m, ‖g (ray u s.val)‖ₑ ^ p ∂torusMeasure m) r')

theorem polyHardy_add {m : ℕ} {p : ℝ} (hp : 0 < p) {f g : (Fin m → ℂ) → ℂ}
    (hf : ContinuousOn f (polydisc m)) (hg : ContinuousOn g (polydisc m)) :
    polyHardy p (fun z => f z + g z) ≤
      (2 : ℝ≥0∞) ^ (max 1 p) * (polyHardy p f + polyHardy p g) := by
  rcases le_total p 1 with hp1 | hp1
  · have htri := polyHardy_triangle_le_one hp hp1 hf hg
    refine htri.trans (le_mul_of_one_le_left (by positivity) ?_)
    rw [max_eq_left hp1, ENNReal.rpow_one]
    norm_num
  · have htri := polyHardy_triangle_ge_one hp1 hf hg
    have hpow := ENNReal.rpow_le_rpow htri hp.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hpow
    have h2 := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
      (polyHardy p f ^ (1 / p)) (polyHardy p g ^ (1 / p)) hp.le
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at h2
    rw [max_eq_right hp1]
    exact hpow.trans h2

theorem polyHardy_sub {m : ℕ} {p : ℝ} (hp : 0 < p) {f g : (Fin m → ℂ) → ℂ}
    (hf : ContinuousOn f (polydisc m)) (hg : ContinuousOn g (polydisc m)) :
    polyHardy p (fun z => f z - g z) ≤
      (2 : ℝ≥0∞) ^ (max 1 p) * (polyHardy p f + polyHardy p g) := by
  have heq : (fun z => f z - g z) = fun z => f z + (-g) z := by ext z; rfl
  rw [heq]
  have hneg : polyHardy p (-g) = polyHardy p g := by
    unfold polyHardy; simp only [Pi.neg_apply, eNorm_neg]
  have hadd := polyHardy_add hp hf hg.neg
  rwa [hneg] at hadd

theorem polyHardy_smul {m : ℕ} {p : ℝ} (hp : 0 < p) (c : ℂ) (f : (Fin m → ℂ) → ℂ) :
    polyHardy p (fun z => c * f z) = ‖c‖ₑ ^ p * polyHardy p f := by
  unfold polyHardy
  have hconst : ‖c‖ₑ ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp.le enorm_ne_top
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have hs : ∀ r : Radius,
      (∫⁻ u : Torus m, ‖c‖ₑ ^ p * ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) =
      ‖c‖ₑ ^ p * ∫⁻ u : Torus m, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m :=
    fun r => lintegral_const_mul' _ _ hconst
  simp_rw [hs]
  rw [← ENNReal.mul_iSup]

lemma mem_expandedArc_full (a t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (x : ℝ) :
    (x : Circle1) ∈ expandedArc a t (1 / t) := by
  have hmin : min ((1 / t) * t) 1 / 2 = 1 / 2 := by
    rw [one_div_mul_cancel ht.ne', min_self]
  rw [expandedArc, hmin]
  let k : ℤ := Int.floor (x - (a - 1 / 2))
  refine ⟨x - (k : ℝ), ?_, ?_⟩
  · have hfl := Int.floor_le (x - (a - 1 / 2))
    have hlt := Int.lt_floor_add_one (x - (a - 1 / 2))
    constructor <;> linarith
  · calc
      ((x - (k : ℝ) : ℝ) : Circle1)
        = ((x + ((-k : ℤ) : ℝ) : ℝ) : Circle1) := by
            simp [sub_eq_add_neg]
      _ = (x : Circle1) := circle_shift x (-k)

theorem eq_global {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr2 : r < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      (N : ℕ) (q t : Fin N → ℝ) (v : Fin N → X → ℂ),
      (∀ i, 0 < t i ∧ t i ≤ 1) →
      (∀ i, Measurable (v i)) →
      (∫⁻ u, (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2) ∂μ) ≤
        C * arcFamilyPower μ p (fun i => circleArc (q i) (t i)) v := by
  have ha : 1 < p / r := (one_lt_div hr).mpr hrp
  have hb : 1 < 2 / r := (one_lt_div hr).mpr hr2
  obtain ⟨C₀, hC₀, H⟩ := periodic_maximal_bound ha hb
  have h2p : (2 : ℝ≥0∞) ^ (p / r) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  refine ⟨C₀ * (2 : ℝ≥0∞) ^ (p / r), ENNReal.mul_ne_top hC₀ h2p, ?_⟩
  intro X _ μ N q t v ht _hv
  have hp : 0 < p := hr.trans hrp
  have hpr : 0 ≤ p / r := by positivity
  have h2r : 0 < 2 / r := by positivity
  unfold arcFamilyPower
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC₀ h2p)]
  apply lintegral_mono; intro u
  let w : Fin N → ℂ := fun i => ((‖v i u‖ ^ r : ℝ) : ℂ)
  let f : Fin N → Circle1 → ℂ := arcCoeffs q t w
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    measurable_const.indicator (measurable_circleArc (q i) (t i))
  have ew (i : Fin N) : ‖w i‖ₑ ^ (2 / r) = ‖v i u‖ₑ ^ 2 := by
    rw [← ofReal_norm]
    dsimp only [w]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le, ofReal_norm,
      ← ENNReal.rpow_mul, show r * (2 / r) = 2 by field_simp, ENNReal.rpow_two]
  have e_ind (i : Fin N) (x : Circle1) :
      ‖f i x‖ₑ ^ (2 / r) = (circleArc (q i) (t i)).indicator (fun _ => ‖v i u‖ₑ ^ 2) x := by
    by_cases hx : x ∈ circleArc (q i) (t i)
    · rw [show f i = (circleArc (q i) (t i)).indicator (fun _ => w i) from rfl,
        Set.indicator_of_mem hx, Set.indicator_of_mem hx, ew i]
    · rw [show f i = (circleArc (q i) (t i)).indicator (fun _ => w i) from rfl,
        Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, eNorm_zero,
        ENNReal.zero_rpow_of_pos h2r]
  have hfinit : (∫⁻ x, (∑ i, ‖f i x‖ₑ ^ (2 / r)) ^ ((p / r) / (2 / r)) ∂haar1) < ∞ := by
    apply lt_of_le_of_lt (b := ∫⁻ _ : Circle1, (∑ i, ‖w i‖ₑ ^ (2 / r)) ^ ((p / r) / (2 / r)) ∂haar1)
    · apply lintegral_mono; intro x
      apply ENNReal.rpow_le_rpow _ (by positivity)
      apply Finset.sum_le_sum; intro i _
      by_cases hx : x ∈ circleArc (q i) (t i)
      · simp [f, arcCoeffs, hx]
      · simp [f, arcCoeffs, hx, ENNReal.zero_rpow_of_pos h2r]
    · simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.sum_ne_top.mpr fun i _ =>
        ENNReal.rpow_ne_top_of_nonneg h2r.le enorm_ne_top)
  have hmax := H N f hf_meas hfinit
  have ex : (p / r) / (2 / r) = p / 2 := by field_simp
  have hpt (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) (i : Fin N) :
      ENNReal.ofReal (t i) * ‖w i‖ₑ ≤ 2 * centeredMax (cutLift (f i)) y := by
    have hc1 : 1 ≤ 1 / t i := (one_le_div (ht i).1).mpr (ht i).2
    have hmem : (y : Circle1) ∈ expandedArc (q i) (t i) (1 / t i) :=
      mem_expandedArc_full (q i) (t i) (ht i).1 (ht i).2 y
    have hleb := lifted_expanded_bound (f i) (ht i).1 hc1 (ht i).2 hy hmem
      ‖w i‖ₑ (fun z hz => by simp [f, arcCoeffs, hz])
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (t i))) hleb
    have htid : ENNReal.ofReal (t i) * ENNReal.ofReal (2 * (1 / t i)) = 2 := by
      rw [← ENNReal.ofReal_mul (ht i).1.le,
        show t i * (2 * (1 / t i)) = 2 by field_simp [(ht i).1.ne'], ENNReal.ofReal_ofNat]
    rwa [← mul_assoc, htid] at hmul
  have hpp (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) :
      (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2) ≤
        (2 : ℝ≥0∞) ^ (p / r) * (∑ i, centeredMax (cutLift (f i)) y ^ (2 / r)) ^ ((p / r) / (2 / r)) := by
    calc
      (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2)
        = (∑ i, (ENNReal.ofReal (t i) * ‖w i‖ₑ) ^ (2 / r)) ^ ((p / r) / (2 / r)) := by
            rw [ex]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ h2r.le, ew i]
      _ ≤ (∑ i, (2 * centeredMax (cutLift (f i)) y) ^ (2 / r)) ^ ((p / r) / (2 / r)) := by
            apply ENNReal.rpow_le_rpow _ (by positivity)
            exact Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hpt y hy i) h2r.le
      _ = (2 : ℝ≥0∞) ^ (p / r) * (∑ i, centeredMax (cutLift (f i)) y ^ (2 / r)) ^ ((p / r) / (2 / r)) := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ h2r.le, ← Finset.mul_sum]
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              show (2 / r) * ((p / r) / (2 / r)) = p / r by field_simp]
  have hint_const :
      (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2) =
        ∫⁻ _y in Ioc (0 : ℝ) 1,
          (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2) ∂volume := by
    rw [setLIntegral_const, Real.volume_Ioc, show (1 : ℝ) - 0 = 1 by ring, ENNReal.ofReal_one,
      mul_one]
  calc
    (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2)
      = ∫⁻ _y in Ioc (0 : ℝ) 1,
          (∑ i, ENNReal.ofReal (t i) ^ (2 / r) * ‖v i u‖ₑ ^ 2) ^ (p / 2) ∂volume := hint_const
    _ ≤ ∫⁻ y in Ioc (0 : ℝ) 1,
          (2 : ℝ≥0∞) ^ (p / r) * (∑ i, centeredMax (cutLift (f i)) y ^ (2 / r)) ^ ((p / r) / (2 / r))
          ∂volume := setLIntegral_mono' measurableSet_Ioc hpp
    _ = (2 : ℝ≥0∞) ^ (p / r) * ∫⁻ y in Ioc (0 : ℝ) 1,
          (∑ i, centeredMax (cutLift (f i)) y ^ (2 / r)) ^ ((p / r) / (2 / r)) ∂volume := by
        rw [lintegral_const_mul' _ _ h2p]
    _ ≤ (2 : ℝ≥0∞) ^ (p / r) * (C₀ * ∫⁻ x, (∑ i, ‖f i x‖ₑ ^ (2 / r)) ^ ((p / r) / (2 / r)) ∂haar1) :=
        mul_le_mul' le_rfl hmax
    _ = C₀ * (2 : ℝ≥0∞) ^ (p / r) *
          ∫⁻ x, (∑ i, (circleArc (q i) (t i)).indicator (fun _ => ‖v i u‖ₑ ^ 2) x) ^ (p / 2) ∂haar1 := by
        simp_rw [e_ind, ex]
        ac_rfl

def mvPolyDilate {d : ℕ} (ρ : ℂ) (Q : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin d) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun k => MvPolynomial.C ρ * MvPolynomial.X k) Q

@[simp]
lemma eval_mvPolyDilate {d : ℕ} (ρ : ℂ) (Q : MvPolynomial (Fin d) ℂ) (w : Fin d → ℂ) :
    MvPolynomial.eval w (mvPolyDilate ρ Q) = MvPolynomial.eval (ρ • w) Q := by
  unfold mvPolyDilate
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf => simp [hf, Pi.smul_apply, smul_eq_mul]

def PolyCompact (m d : ℕ) (p : ℝ) (Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)) : Prop :=
  ∀ (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ),
    (∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ 1) →
    ∃ (φ : ℕ → ℕ) (g : (Fin m → ℂ) → ℂ),
      StrictMono φ ∧ DifferentiableOn ℂ g (polydisc m) ∧ polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q (φ n)) - g z))
        atTop (𝓝 0)

theorem poly_mvPoly_ne_top {d : ℕ} {p : ℝ} (hp : 0 < p) (Q : MvPolynomial (Fin d) ℂ) :
    polyHardy p (fun w => MvPolynomial.eval w Q) ≠ ∞ := by
  have hcont : ContinuousOn (fun w => MvPolynomial.eval w Q) (closedPolydisc d) :=
    (differentiable_mvPolynomial_eval Q).continuous.continuousOn
  have hc : IsCompact (closedPolydisc d) := by
    have heq : closedPolydisc d = Set.pi Set.univ fun _ : Fin d => Metric.closedBall (0 : ℂ) 1 := by
      ext w; simp [closedPolydisc]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hcont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (fun _ => by simp))
  have hle : polyHardy p (fun w => MvPolynomial.eval w Q) ≤ ENNReal.ofReal M ^ p := by
    apply iSup_le; intro r
    calc
      ∫⁻ u : Torus d, ‖MvPolynomial.eval (ray u r.val) Q‖ₑ ^ p ∂torusMeasure d
        ≤ ∫⁻ _u : Torus d, ENNReal.ofReal M ^ p ∂torusMeasure d := by
            apply lintegral_mono; intro u
            apply ENNReal.rpow_le_rpow _ hp.le
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal (hM _ fun j => ?_)
            change ‖(r.val : ℂ) * boundaryPoint (u j)‖ ≤ 1
            have hb : ‖boundaryPoint (u j)‖ = 1 := Circle.norm_coe _
            rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos r.property.1]
            exact r.property.2.le
      _ = ENNReal.ofReal M ^ p := by simp [measure_univ]
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hle

theorem poly_eval_zero_of_polyHardy_eq_zero {d : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc d))
    (h0 : polyHardy p f = 0) {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    f w = 0 := by
  obtain ⟨ρ, hρ0, hρ1, hle⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ j, ‖w j‖ ≤ ρ := by
    cases d with
    | zero => exact ⟨0, le_rfl, zero_lt_one, fun j => j.elim0⟩
    | succ d' =>
      exact ⟨Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ fun j => ‖w j‖,
        le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖w j‖) (Finset.mem_univ 0)),
        (Finset.sup'_lt_iff _).mpr fun j _ => hw j,
        fun j => Finset.le_sup' (fun j => ‖w j‖) (Finset.mem_univ j)⟩
  have hev := polydisc_point_eval hp hρ0 hρ1 hf hle
  rw [h0, mul_zero] at hev
  have hnn : ‖f w‖ₑ ^ p = 0 := le_antisymm hev zero_le'
  rw [ENNReal.rpow_eq_zero_iff] at hnn
  apply norm_eq_zero.mp
  rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
  · simpa using h1
  · exact absurd hp (not_lt.mpr h2.le)

theorem poly_bounded_of_compact {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (hcomp : PolyCompact m d p Φ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ Q : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1 ∧
      ((n + 1 : ℕ) : ℝ≥0∞) < polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) := by
    intro n
    have hlt := hnot ((n + 1 : ℕ) : ℝ≥0∞) (by simp)
    obtain ⟨Q, hQ⟩ := hlt
    have hQpos : 0 < polyHardy p (fun w => MvPolynomial.eval w Q) := by
      by_contra hz
      have h0 : polyHardy p (fun w => MvPolynomial.eval w Q) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hz)
      have hvan : ∀ z ∈ polydisc m, MvPolynomial.eval (Φ z) Q = 0 := fun z hz =>
        poly_eval_zero_of_polyHardy_eq_zero hp (differentiable_mvPolynomial_eval Q).differentiableOn h0 (hΦ hz)
      have hL0 : polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) = 0 := by
        unfold polyHardy
        have hz_ray : ∀ (r : Radius) (u : Torus m), MvPolynomial.eval (Φ (ray u r.val)) Q = 0 :=
          fun r u => hvan _ (ray_radius_mem u r)
        refine le_antisymm (iSup_le fun r => ?_) zero_le
        have hzr : (∫⁻ u : Torus m, ‖MvPolynomial.eval (Φ (ray u r.val)) Q‖ₑ ^ p ∂torusMeasure m) = 0 := by
          simp [hz_ray r, ENNReal.zero_rpow_of_pos hp]
        exact hzr.le
      rw [hL0] at hQ
      exact not_lt_of_ge zero_le hQ
    have hQfin : polyHardy p (fun w => MvPolynomial.eval w Q) ≠ ∞ := poly_mvPoly_ne_top hp Q
    let c : ℝ := (polyHardy p (fun w => MvPolynomial.eval w Q)).toReal ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (ENNReal.toReal_pos hQpos.ne' hQfin) _
    let Q' : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.C (c : ℂ) * Q
    have hcpow : ‖(c : ℂ)‖ₑ ^ p = (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
        ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp.le]
      dsimp only [c]
      rw [← Real.rpow_mul (ENNReal.toReal_nonneg),
        show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQpos.ne' hQfin),
        ENNReal.ofReal_toReal hQfin]
    have hevQ' : (fun w => MvPolynomial.eval w Q') = fun w => (c : ℂ) * MvPolynomial.eval w Q := by
      ext w; simp [Q']
    have hevCompQ' : (fun z => MvPolynomial.eval (Φ z) Q') = fun z => (c : ℂ) * MvPolynomial.eval (Φ z) Q := by
      ext z; simp [Q']
    refine ⟨Q', ?_, ?_⟩
    · rw [hevQ', polyHardy_smul hp, hcpow, ENNReal.inv_mul_cancel hQpos.ne' hQfin]
    · rw [hevCompQ', polyHardy_smul hp, hcpow]
      calc
        ((n + 1 : ℕ) : ℝ≥0∞)
          = ((n + 1 : ℕ) : ℝ≥0∞) * (polyHardy p (fun w => MvPolynomial.eval w Q) *
              (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hQpos.ne' hQfin, mul_one]
        _ = (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ *
              (((n + 1 : ℕ) : ℝ≥0∞) * polyHardy p (fun w => MvPolynomial.eval w Q)) := by ring
        _ < (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ *
              polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hQfin) (ENNReal.inv_ne_top.mpr hQpos.ne') hQ
  choose Q hQ1 hQ2 using hex
  obtain ⟨φ, g, hφ, hg_diff, hgfin, hlim⟩ := hcomp Q hQ1
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hlim) 1 zero_lt_one)
  let K2 : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (max 1 p)
  have hK2 : K2 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hle_tot : ∀ n ≥ N, polyHardy p (fun z => MvPolynomial.eval (Φ z) (Q (φ n))) ≤
      K2 * (1 + polyHardy p g) := by
    intro n hn
    have hsplit : (fun z => MvPolynomial.eval (Φ z) (Q (φ n))) =
        fun z => (MvPolynomial.eval (Φ z) (Q (φ n)) - g z) + g z := by ext z; ring
    rw [hsplit]
    have hc1 : ContinuousOn (fun z => MvPolynomial.eval (Φ z) (Q (φ n)) - g z) (polydisc m) :=
      ((differentiable_mvPolynomial_eval (Q (φ n))).continuous.continuousOn.comp hd.continuousOn hΦ).sub
        hg_diff.continuousOn
    have hadd := polyHardy_add hp hc1 hg_diff.continuousOn
    refine hadd.trans (mul_le_mul_of_nonneg_left (add_le_add (hN n hn) le_rfl) (by positivity))
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hK2 (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hgfin⟩))
  let M : ℕ := max N k
  have hbdM := hle_tot M (le_max_left _ _)
  have hgtM := hQ2 (φ M)
  have hMk : k ≤ φ M := (le_max_right N k).trans (hφ.id_le M)
  have hlt : K2 * (1 + polyHardy p g) < ((φ M + 1 : ℕ) : ℝ≥0∞) := by
    refine hk.trans_le (Nat.cast_le.mpr (by omega))
  exact absurd (lt_of_lt_of_le hgtM hbdM) (not_lt.mpr hlt.le)

theorem eq_compact {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → (Fin (d + 1) → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (hcomp : PolyCompact m d p Φ) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 → ∀ Q : MvPolynomial (Fin (d + 1)) ℂ,
        polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) ≤
          ε * polyHardy p (fun w => MvPolynomial.eval w Q) := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ (ρ : ℝ) (Q : MvPolynomial (Fin (d + 1)) ℂ),
      (1 - (2 : ℝ)⁻¹ ^ (n + 1)) ≤ ρ ∧ ρ < 1 ∧
      polyHardy p (fun w => MvPolynomial.eval w Q) ≤ 1 ∧
      ε < polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) := by
    intro n
    have hρ₀ : 0 < 1 - (2 : ℝ)⁻¹ ^ (n + 1) := by
      have hhalf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      linarith
    have hρ₁ : 1 - (2 : ℝ)⁻¹ ^ (n + 1) < 1 := by linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
    obtain ⟨ρ, hρ1, hρ2, Q, hQ⟩ := hnot (1 - (2 : ℝ)⁻¹ ^ (n + 1)) hρ₀ hρ₁
    have hQpos : 0 < polyHardy p (fun w => MvPolynomial.eval w Q) := by
      by_contra hz
      have h0 : polyHardy p (fun w => MvPolynomial.eval w Q) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hz)
      have hvan : ∀ z ∈ polydisc m, MvPolynomial.eval (Φ z) Q = 0 := fun z hz =>
        poly_eval_zero_of_polyHardy_eq_zero hp (differentiable_mvPolynomial_eval Q).differentiableOn h0 (hΦ hz)
      have hvan_dil : ∀ z ∈ polydisc m, MvPolynomial.eval ((ρ : ℂ) • Φ z) Q = 0 := fun z hz => by
        refine poly_eval_zero_of_polyHardy_eq_zero hp (differentiable_mvPolynomial_eval Q).differentiableOn h0 fun k => ?_
        have hρpos : 0 < ρ := hρ₀.trans_le hρ1
        change ‖(ρ : ℂ) * Φ z k‖ < 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
        exact (mul_le_of_le_one_left (norm_nonneg _) hρ2.le).trans_lt (hΦ hz k)
      have hL0 : polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) = 0 := by
        unfold polyHardy
        have hz_ray : ∀ (r : Radius) (u : Torus m),
            MvPolynomial.eval (Φ (ray u r.val)) Q - MvPolynomial.eval ((ρ : ℂ) • Φ (ray u r.val)) Q = 0 :=
          fun r u => by rw [hvan _ (ray_radius_mem u r), hvan_dil _ (ray_radius_mem u r), sub_zero]
        refine le_antisymm (iSup_le fun r => ?_) zero_le
        have hzr : (∫⁻ u : Torus m, ‖MvPolynomial.eval (Φ (ray u r.val)) Q -
            MvPolynomial.eval ((ρ : ℂ) • Φ (ray u r.val)) Q‖ₑ ^ p ∂torusMeasure m) = 0 := by
          trans ∫⁻ _ : Torus m, (0 : ℝ≥0∞) ∂torusMeasure m
          · apply lintegral_congr; intro u
            have hu := hz_ray r u
            change ‖MvPolynomial.eval (Φ (ray u r.val)) Q - MvPolynomial.eval (ρ • Φ (ray u r.val)) Q‖ₑ ^ p = 0
            have hsm : ρ • Φ (ray u r.val) = (ρ : ℂ) • Φ (ray u r.val) := by
              ext k; simp [Algebra.smul_def]
            rw [hsm, hu, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
          · simp
        exact hzr.le
      rw [hL0] at hQ
      exact not_lt_of_ge zero_le hQ
    have hQfin : polyHardy p (fun w => MvPolynomial.eval w Q) ≠ ∞ := poly_mvPoly_ne_top hp Q
    let c : ℝ := (polyHardy p (fun w => MvPolynomial.eval w Q)).toReal ^ (-(1 / p))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (ENNReal.toReal_pos hQpos.ne' hQfin) _
    let Q' : MvPolynomial (Fin (d + 1)) ℂ := MvPolynomial.C (c : ℂ) * Q
    have hcpow : ‖(c : ℂ)‖ₑ ^ p = (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
        ENNReal.ofReal_rpow_of_nonneg hc_pos.le hp.le]
      dsimp only [c]
      rw [← Real.rpow_mul ENNReal.toReal_nonneg,
        show -(1 / p) * p = -1 by field_simp, Real.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQpos.ne' hQfin),
        ENNReal.ofReal_toReal hQfin]
    have hevQ' : (fun w => MvPolynomial.eval w Q') = fun w => (c : ℂ) * MvPolynomial.eval w Q := by
      ext w; simp [Q']
    have hevCompQ' : (fun z => MvPolynomial.eval (Φ z) Q' - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q') =
        fun z => (c : ℂ) * (MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) := by
      ext z; simp [Q']; ring
    refine ⟨ρ, Q', hρ1, hρ2, ?_, ?_⟩
    · rw [hevQ', polyHardy_smul hp, hcpow, ENNReal.inv_mul_cancel hQpos.ne' hQfin]
    · rw [hevCompQ', polyHardy_smul hp, hcpow]
      calc
        ε = ε * (polyHardy p (fun w => MvPolynomial.eval w Q) *
              (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹) := by
              rw [ENNReal.mul_inv_cancel hQpos.ne' hQfin, mul_one]
        _ = (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ *
              (ε * polyHardy p (fun w => MvPolynomial.eval w Q)) := by ring
        _ < (polyHardy p (fun w => MvPolynomial.eval w Q))⁻¹ *
              polyHardy p (fun z => MvPolynomial.eval (Φ z) Q - MvPolynomial.eval ((ρ : ℂ) • Φ z) Q) :=
              ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr hQfin) (ENNReal.inv_ne_top.mpr hQpos.ne') hQ
  choose ρ Q hρ1 hρ2 hQ1 hQ_gt using hex
  let K2 : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (max 1 p)
  let M₀ : ℝ := (2 * K2.toReal) ^ (-(1 / p))
  have hK2pos : 0 < K2.toReal := ENNReal.toReal_pos (by unfold K2; positivity)
    (by unfold K2; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
  have hM₀pos : 0 < M₀ := Real.rpow_pos_of_pos (by positivity) _
  let P : ℕ → MvPolynomial (Fin (d + 1)) ℂ := fun n =>
    MvPolynomial.C (M₀ : ℂ) * (Q n - mvPolyDilate (ρ n : ℂ) (Q n))
  have hP1 : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ 1 := by
    intro n
    have hev : (fun w => MvPolynomial.eval w (P n)) =
        fun w => (M₀ : ℂ) * (MvPolynomial.eval w (Q n) - MvPolynomial.eval ((ρ n : ℂ) • w) (Q n)) := by
      ext w; simp [P]
    rw [hev, polyHardy_smul hp]
    have hdil : polyHardy p (fun w => MvPolynomial.eval ((ρ n : ℂ) • w) (Q n)) ≤ 1 := by
      have hρpos : 0 < ρ n := by
        have hhalf : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        linarith [hρ1 n]
      exact (polyHardy_dilation_le hρpos (hρ2 n).le (fun w => MvPolynomial.eval w (Q n))).trans (hQ1 n)
    have hg_cont : ContinuousOn (fun w => MvPolynomial.eval ((ρ n : ℂ) • w) (Q n)) (polydisc (d + 1)) := by
      have hc : ContinuousOn (fun w => MvPolynomial.eval w (mvPolyDilate (ρ n : ℂ) (Q n))) (polydisc (d + 1)) :=
        (differentiable_mvPolynomial_eval (mvPolyDilate (ρ n : ℂ) (Q n))).continuous.continuousOn
      simpa only [eval_mvPolyDilate] using hc
    have hsub := polyHardy_sub hp
      (differentiable_mvPolynomial_eval (Q n)).continuous.continuousOn hg_cont
    have hsub2 : polyHardy p (fun w => MvPolynomial.eval w (Q n) - MvPolynomial.eval ((ρ n : ℂ) • w) (Q n)) ≤
        2 * K2 := by
      refine hsub.trans ?_
      have h21 : polyHardy p (fun w => MvPolynomial.eval w (Q n)) +
          polyHardy p (fun w => MvPolynomial.eval ((ρ n : ℂ) • w) (Q n)) ≤ 2 := by
        simpa [one_add_one_eq_two] using add_le_add (hQ1 n) hdil
      exact (mul_le_mul_of_nonneg_left h21 (by positivity)).trans_eq (by ring)
    have hM0pow : ‖(M₀ : ℂ)‖ₑ ^ p = (2 * K2)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM₀pos,
        ENNReal.ofReal_rpow_of_nonneg hM₀pos.le hp.le]
      dsimp only [M₀]
      rw [← Real.rpow_mul (by positivity), show -(1 / p) * p = -1 by field_simp,
        Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (by unfold K2; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))]
    rw [hM0pow]
    calc
      (2 * K2)⁻¹ * polyHardy p (fun w => MvPolynomial.eval w (Q n) - MvPolynomial.eval ((ρ n : ℂ) • w) (Q n))
        ≤ (2 * K2)⁻¹ * (2 * K2) := mul_le_mul_of_nonneg_left hsub2 (by positivity)
      _ = 1 := ENNReal.inv_mul_cancel (by positivity) (ENNReal.mul_ne_top (by norm_num)
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
  obtain ⟨φ, g, hφ, hg_diff, _, hlim⟩ := hcomp P hP1
  have hg_zero : ∀ z ∈ polydisc m, g z = 0 := by
    intro z hz
    let r_z : ℝ := Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ fun k => ‖Φ z k‖
    -- Wait: what if m = 0 or d+1? d+1 ≥ 1 so Fin (d+1) is Nonempty!
    have hr_z0 : 0 ≤ r_z := le_trans (norm_nonneg _) (Finset.le_sup' (fun k => ‖Φ z k‖) (Finset.mem_univ 0))
    have hr_z1 : r_z < 1 := (Finset.sup'_lt_iff _).mpr fun k _ => hΦ hz k
    obtain ⟨C_dil, hC_dil, HC_dil⟩ := polydisc_dilation_sub_bound (m := d + 1) hp hr_z0 hr_z1
    have hP_eval_zero : Tendsto (fun n => MvPolynomial.eval (Φ z) (P (φ n))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hρ_tend : Tendsto (fun n => ρ (φ n)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun n => 1 - (2 : ℝ)⁻¹ ^ (φ n + 1)) atTop (𝓝 (1 - 0)) := by
          refine tendsto_const_nhds.sub ?_
          have hpow : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 0) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
          exact hpow.comp hφ.tendsto_atTop
        rw [sub_zero] at h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => hρ1 (φ n)) (fun n => (hρ2 (φ n)).le)
      have hrz_pos : 0 < (1 - r_z) / 4 := by linarith
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hρ_tend ((1 - r_z) / 4) hrz_pos
      have hδ' : 0 < δ / (M₀ * C_dil + 1) := by positivity
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hρ_tend (δ / (M₀ * C_dil + 1)) hδ'
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have hn1 : 1 - (1 - r_z) / 4 ≤ ρ (φ n) := by
        have hd1 : dist (ρ (φ n)) 1 < (1 - r_z) / 4 := hN1 n ((le_max_left _ _).trans hn)
        rw [Real.dist_eq, abs_lt] at hd1
        linarith
      have hn2 := hN2 n ((le_max_right _ _).trans hn)
      have hdiff_dil := HC_dil (fun w => MvPolynomial.eval w (Q (φ n)))
        (differentiable_mvPolynomial_eval _).differentiableOn
        (ne_top_of_le_ne_top (by norm_num) (hQ1 (φ n)))
        (Φ z) (fun k => Finset.le_sup' (fun k => ‖Φ z k‖) (Finset.mem_univ k))
        (ρ (φ n)) hn1 (hρ2 (φ n)).le
      have hpoly_real : (polyHardy p (fun w => MvPolynomial.eval w (Q (φ n)))).toReal ^ (1 / p) ≤ 1 :=
        Real.rpow_le_one ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hQ1 (φ n))) (by positivity)
      have hdist_r : 1 - ρ (φ n) < δ / (M₀ * C_dil + 1) := by
        have hd : dist (ρ (φ n)) 1 < δ / (M₀ * C_dil + 1) := hn2
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hρ2 (φ n)).le), neg_sub] at hd
        exact hd
      have hev_p : MvPolynomial.eval (Φ z) (P (φ n)) =
          (M₀ : ℂ) * (MvPolynomial.eval (Φ z) (Q (φ n)) - MvPolynomial.eval ((ρ (φ n) : ℂ) • Φ z) (Q (φ n))) := by
        simp [P]
      rw [dist_zero_right, hev_p, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM₀pos]
      have h1ρ : 0 ≤ 1 - ρ (φ n) := sub_nonneg.mpr (hρ2 (φ n)).le
      have hMC1 : 0 < M₀ * C_dil + 1 := add_pos_of_nonneg_of_pos (mul_nonneg hM₀pos.le hC_dil) zero_lt_one
      calc
        M₀ * ‖MvPolynomial.eval (Φ z) (Q (φ n)) - MvPolynomial.eval ((ρ (φ n) : ℂ) • Φ z) (Q (φ n))‖
          ≤ M₀ * (C_dil * (1 - ρ (φ n)) * 1) := by
              gcongr
              exact hdiff_dil.trans (mul_le_mul_of_nonneg_left hpoly_real (mul_nonneg hC_dil h1ρ))
        _ = (M₀ * C_dil) * (1 - ρ (φ n)) := by ring
        _ ≤ (M₀ * C_dil + 1) * (1 - ρ (φ n)) := by
              have hlt1 : M₀ * C_dil ≤ M₀ * C_dil + 1 := by linarith
              exact mul_le_mul_of_nonneg_right hlt1 h1ρ
        _ < (M₀ * C_dil + 1) * (δ / (M₀ * C_dil + 1)) :=
              mul_lt_mul_of_pos_left hdist_r hMC1
        _ = δ := mul_div_cancel₀ _ hMC1.ne'
    -- Also pointwise convergence to g z by polydisc_point_eval
    have hP_eval_g : Tendsto (fun n => MvPolynomial.eval (Φ z) (P (φ n)) - g z) atTop (𝓝 0) := by
      obtain ⟨r_m, hr_m0, hr_m1, hzm⟩ : ∃ r_m : ℝ, 0 ≤ r_m ∧ r_m < 1 ∧ ∀ j, ‖z j‖ ≤ r_m := by
        cases m with
        | zero => exact ⟨0, le_rfl, zero_lt_one, fun j => j.elim0⟩
        | succ m' =>
          exact ⟨Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ fun j => ‖z j‖,
            le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ 0)),
            (Finset.sup'_lt_iff _).mpr fun j _ => hz j,
            fun j => Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ j)⟩
      let C_pt : ℝ := ((3 + r_m) / (1 - r_m)) ^ (2 * m)
      have hC_pt_pos : 0 < C_pt := by positivity
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hδp_pos : 0 < ENNReal.ofReal δ ^ p :=
        ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top
      have hε_pos : 0 < ENNReal.ofReal δ ^ p / (2 * ENNReal.ofReal C_pt) :=
        ENNReal.div_pos hδp_pos.ne' (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hlim) _ hε_pos)
      refine ⟨N, fun n hn => ?_⟩
      have hdiff_n : DifferentiableOn ℂ (fun w => MvPolynomial.eval (Φ w) (P (φ n)) - g w) (polydisc m) :=
        ((differentiable_mvPolynomial_eval (P (φ n))).differentiableOn.comp hd hΦ).sub hg_diff
      have hpt := polydisc_point_eval hp hr_m0 hr_m1 hdiff_n hzm
      have hbd : ‖MvPolynomial.eval (Φ z) (P (φ n)) - g z‖ₑ ^ p < ENNReal.ofReal δ ^ p := by
        calc
          ‖MvPolynomial.eval (Φ z) (P (φ n)) - g z‖ₑ ^ p
            ≤ ENNReal.ofReal C_pt * polyHardy p (fun w => MvPolynomial.eval (Φ w) (P (φ n)) - g w) := hpt
          _ ≤ ENNReal.ofReal C_pt * (ENNReal.ofReal δ ^ p / (2 * ENNReal.ofReal C_pt)) :=
                mul_le_mul_of_nonneg_left (hN n hn) (by positivity)
          _ = ENNReal.ofReal δ ^ p / 2 := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                  ← mul_assoc, mul_left_comm (ENNReal.ofReal C_pt),
                  ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hC_pt_pos).ne' ENNReal.ofReal_ne_top,
                  mul_one, ← ENNReal.div_eq_inv_mul]
          _ < ENNReal.ofReal δ ^ p :=
                ENNReal.half_lt_self hδp_pos.ne' (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
      have hlt_en : ‖MvPolynomial.eval (Φ z) (P (φ n)) - g z‖ₑ < ENNReal.ofReal δ :=
        (ENNReal.rpow_lt_rpow_iff hp).mp hbd
      rw [dist_zero_right]
      rw [← ofReal_norm] at hlt_en
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hlt_en
    have hconst : Tendsto (fun _ : ℕ => g z) atTop (𝓝 (0 - 0)) := by
      have hsub := hP_eval_zero.sub hP_eval_g
      convert hsub using 1
      ext n
      ring
    rw [sub_zero] at hconst
    exact tendsto_const_nhds_iff.mp hconst
  have hP_lim : Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Φ z) (P (φ n)))) atTop (𝓝 0) := by
    refine hlim.congr fun n => ?_
    apply iSup_congr; intro r; apply lintegral_congr; intro u
    dsimp only
    rw [hg_zero _ (ray_radius_mem u r), sub_zero]
  have h2K2_ne : 2 * K2 ≠ ∞ := ENNReal.mul_ne_top (by norm_num) (by
    unfold K2; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
  have hM0_pos : 0 < (2 * K2)⁻¹ * ε :=
    ENNReal.mul_pos (ENNReal.inv_pos.mpr h2K2_ne).ne' hε.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hP_lim) _ hM0_pos)
  have hlow : (2 * K2)⁻¹ * ε < polyHardy p (fun z => MvPolynomial.eval (Φ z) (P (φ N))) := by
    have hev : (fun z => MvPolynomial.eval (Φ z) (P (φ N))) =
        fun z => (M₀ : ℂ) * (MvPolynomial.eval (Φ z) (Q (φ N)) - MvPolynomial.eval ((ρ (φ N) : ℂ) • Φ z) (Q (φ N))) := by
      ext z; simp [P]
    have hM0pow : ‖(M₀ : ℂ)‖ₑ ^ p = (2 * K2)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM₀pos,
        ENNReal.ofReal_rpow_of_nonneg hM₀pos.le hp.le]
      dsimp only [M₀]
      rw [← Real.rpow_mul (by positivity), show -(1 / p) * p = -1 by field_simp,
        Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal (by unfold K2; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))]
    rw [hev, polyHardy_smul hp, hM0pow]
    have h2K2_inv_ne_top : (2 * K2)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
    exact ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr h2K2_ne) h2K2_inv_ne_top (hQ_gt (φ N))
  exact absurd (lt_of_lt_of_le hlow (hN N le_rfl)) (lt_irrefl _)

end
end PolydiscLean
