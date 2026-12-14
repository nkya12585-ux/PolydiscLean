import PolydiscLean.CoreGridBound
open scoped ENNReal NNReal
open MeasureTheory
namespace PolydiscLean
noncomputable section
set_option maxHeartbeats 1600000 in
lemma collar_mesh_finset {d : ℕ} {p : ℝ} (hp : 0 < p) :
    let c : ℝ := 8 * (Real.pi + 1)
    let r : ℝ := min (1 / 2 : ℝ) (p / 2)
    let L : ℕ := Nat.ceil (2 / r) + 1
    ∃ C D E : ℝ≥0∞, C ≠ ⊤ ∧ D ≠ ⊤ ∧ E ≠ ⊤ ∧
      ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
        DifferentiableOn ℂ Φ (polydisc m) → Set.MapsTo Φ (polydisc m) (polydisc (d + 1)) →
        ∀ {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ},
          Filter.Tendsto σ Filter.atTop Filter.atTop →
          (∀ᵐ u ∂torusMeasure m, Filter.Tendsto (fun n => Φ (ray u ↑↑(radii (σ n))))
            Filter.atTop (nhds (W u))) →
          (∀ᵐ w ∂Measure.map W (torusMeasure m), w ∈ closedPolydisc (d + 1)) →
          ∀ j : Fin (d + 1),
            let μ := Measure.map W (torusMeasure m)
            oneCoordinateTestPowerConstantTotal μ p 1 ≠ ⊤ →
            ∀ b : ℝ,
            let ν := μ.restrict (polydiscCollar (d+1) b)
            let κ := μ.restrict (polydiscCore (d+1) b)
            ∀ (S : Finset (ℕ × ℤ × ℤ)), (∀ q ∈ S, q.2 ∈ activeMesh q.1) →
            ∀ (s₀ : ℝ), 0 < s₀ → s₀ ≤ 1 → (∀ q ∈ S, scaleWidth q.1 ≤ s₀) →
            ∀ (F : MvPolynomial (Fin (d + 1)) ℂ),
              ∀ B : ℝ≥0∞, CoreGridBound κ p j F S B →
              ∫⁻ y : Torus m × Circle1,
                  squareEnergy (areaMeasure.restrict (cone c y.2))
                    ((⋃ q ∈ S, {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}).indicator
                      (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                        deriv (fun u' => Polynomial.eval u'
                          (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                          (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤
                C * oneCoordinateTestPowerConstantTotal ν p 1 *
                  polyHardy p (fun w => MvPolynomial.eval w F) +
                min (D * B) (E * (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
                  oneCoordinateTestPowerConstantTotal κ p (min (2 ^ k * s₀) 1) ^ (r / p)) ^ (p / r) *
                  polyHardy p (fun w => MvPolynomial.eval w F)) := by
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
  obtain ⟨U,hU,hout⟩ := collar_peak_split (d := d) hr hrp hr1 L hLr
  let D := (256 : ℝ≥0∞) ^ (p / 2) * K₁
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)) hK₁_top
  refine ⟨D * U * C₃, D, D * K₂' * C₃,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hU) hC₃_top, hD,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hK₂'_top) hC₃_top, ?_⟩
  intro m Φ hd hΦ W σ hσ htrace hμ j μ hA1 b ν κ S hS s₀ hs₀_pos hs₀_le hs₀ F B hB
  have hν : oneCoordinateTestPowerConstantTotal ν p 1 ≠ ⊤ := ne_top_of_le_ne_top hA1
    (oneCoordinateTestPowerConstantTotal_mono_measure Measure.restrict_le_self p 1)
  have hκ : oneCoordinateTestPowerConstantTotal κ p 1 ≠ ⊤ := ne_top_of_le_ne_top hA1
    (oneCoordinateTestPowerConstantTotal_mono_measure Measure.restrict_le_self p 1)
  have hκj : oneCoordinateTestPowerConstant κ p 1 j ≠ ⊤ :=
    ne_top_of_le_ne_top hκ (le_iSup (oneCoordinateTestPowerConstant κ p 1) j)
  have hK₂ := hK₂_uniform κ (ae_restrict_of_ae hμ) j (discWindowTestBound_of_lt_top κ j hκj)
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
  have hstep3 : vectorPower κ p
        (fun w m_idx => polynomialWindowPeak j (a' m_idx) (t' m_idx) L (P' m_idx) w) ≤
      K₂' * arcFamilyPower (Measure.map boundaryValues (torusMeasure d)) p
        (fun m_idx => circleArc (a' m_idx) (t' m_idx)) (fun m_idx w => MvPolynomial.eval w (P' m_idx)) *
        (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
          oneCoordinateTestPowerConstant κ p (min (2 ^ k * s₀) 1) j ^ (r / p)) ^ (p / r) := by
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
    _ ≤ _ := by
      let X := fun w i => polynomialWindowPeak j (a' i) (t' i) L (P' i) w
      have ho := hout μ hμ b hν j (N*n) a' t' P' (fun i => ⟨ht_pos _, ht_le_one _⟩)
      have hb : vectorPower κ p X ≤ B := hB N q (fun i => (e i).2) le_rfl L n Q hQ
      rw [← mul_assoc]
      refine (mul_le_mul' (le_refl D) ho).trans ?_
      rw [mul_add]
      apply add_le_add
      · refine (mul_le_mul' (le_refl D) (mul_le_mul' le_rfl harc_le)).trans ?_
        exact le_of_eq (by ac_rfl)
      · refine le_min (mul_le_mul' le_rfl hb) ?_
        refine (mul_le_mul' (le_refl D) (hstep3.trans
          (mul_le_mul' (mul_le_mul' le_rfl harc_le) le_rfl))).trans ?_
        have ht : (∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstant κ p (min (2 ^ k * s₀) 1) j ^ (r / p)) ≤
            ∑' k : ℕ, ENNReal.ofReal (2 ^ (-(↑L * r - 1))) ^ k *
            oneCoordinateTestPowerConstantTotal κ p (min (2 ^ k * s₀) 1) ^ (r / p) :=
          ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (le_iSup (oneCoordinateTestPowerConstant κ p _) j)
              (div_pos hr hp).le)
        refine (mul_le_mul' (le_refl D) (mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow ht (div_pos hp hr).le))).trans ?_
        exact le_of_eq (by ac_rfl)

end
end PolydiscLean
