import PolydiscLean.TheoremAllSufficiency

open MeasureTheory Filter Finset Set Metric
open scoped ENNReal Topology

namespace PolydiscLean

noncomputable section

/-- A polynomial sequence converges to zero uniformly on each smaller closed polydisc. -/
def LocallyNullPolynomials {d : ℕ} (Q : ℕ → MvPolynomial (Fin d) ℂ) : Prop :=
  ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
    TendstoUniformlyOn (fun n z => MvPolynomial.eval z (Q n)) (fun _ => (0 : ℂ))
      atTop {z | ∀ k, ‖z k‖ ≤ ρ}

theorem finite_test_scale_of_tendsto_zero {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) (p : ℝ)
    (h : Tendsto (oneCoordinateTestPowerConstantTotal μ p) (𝓝[>] 0) (𝓝 0)) :
    ∃ s : ℝ, 0 < s ∧ oneCoordinateTestPowerConstantTotal μ p s ≠ ∞ := by
  have hset := (ENNReal.tendsto_nhds_zero.mp h) 1 zero_lt_one
  change {s : ℝ | oneCoordinateTestPowerConstantTotal μ p s ≤ 1} ∈ nhdsWithin 0 (Ioi 0) at hset
  rw [Metric.mem_nhdsWithin_iff] at hset
  obtain ⟨δ, hδ, hδset⟩ := hset
  have hs : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact ⟨δ / 2, half_pos hδ, ne_top_of_le_ne_top ENNReal.one_ne_top
    (hδset ⟨hs, half_pos hδ⟩)⟩

/-- The polynomial in the remaining coordinates obtained by evaluating the slice derivative. -/
def derivativeSlicePolynomial {d : ℕ} (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ)
    (u : ℂ) : MvPolynomial (Fin d) ℂ :=
  (Polynomial.derivative (slicePoly j F)).eval (MvPolynomial.C u)

theorem derivativeSlicePolynomial_eval {d : ℕ} (j : Fin (d + 1))
    (F : MvPolynomial (Fin (d + 1)) ℂ) (u : ℂ) (v : Fin d → ℂ) :
    MvPolynomial.eval v (derivativeSlicePolynomial j F u) =
      deriv (fun z => MvPolynomial.eval (j.insertNth z v) F) u := by
  have he : (fun z => MvPolynomial.eval (j.insertNth z v) F) =
      fun z => ((slicePoly j F).map (MvPolynomial.eval v)).eval z := by
    funext z
    simpa only [Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
      (slicePoly_eval j F (j.insertNth z v))
  rw [he, Polynomial.deriv, Polynomial.derivative_map]
  unfold derivativeSlicePolynomial
  rw [Polynomial.eval_map, ← Polynomial.eval₂_hom]
  simp only [MvPolynomial.eval_C]

theorem derivativeSlicePolynomial_locallyNull {d : ℕ}
    {Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ} (hQ : LocallyNullPolynomials Q)
    (j : Fin (d + 1)) {u : ℂ} (hu : ‖u‖ < 1) :
    LocallyNullPolynomials (fun n => derivativeSlicePolynomial j (Q n) u) := by
  intro ρ hρ0 hρ1
  simpa only [derivativeSlicePolynomial_eval] using
    polyHardy_oneVar_deriv_slice_null Q hQ j hu ρ hρ0 hρ1

theorem derivativeSlicePolynomial_bounded {d : ℕ} {p ρ : ℝ}
    (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (j : Fin (d + 1)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ F : MvPolynomial (Fin (d + 1)) ℂ, ∀ u : ℂ, ‖u‖ ≤ ρ →
      polyHardy p (fun v => MvPolynomial.eval v (derivativeSlicePolynomial j F u)) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w F) := by
  obtain ⟨C, hC, H⟩ := deriv_ball_bound_uniform hp hρ0 hρ1 j
  refine ⟨C, hC, fun F u hu => ?_⟩
  let P := derivativeSlicePolynomial j F u
  have hd := differentiable_mvPolynomial_eval P
  rw [hardy_closed_boundary hd.differentiableOn hd.continuous.continuousOn hp]
  simpa only [show ∀ x : Torus d, ray x 1 = boundaryValues x from fun x => by
    funext k; simp [ray, boundaryValues], P, derivativeSlicePolynomial_eval] using H F hu

theorem derivativeSlicePolynomial_eval_joint {d : ℕ} (j : Fin (d + 1))
    (F : MvPolynomial (Fin (d + 1)) ℂ) :
    Continuous (fun x : ℂ × (Fin d → ℂ) => MvPolynomial.eval x.2
      (derivativeSlicePolynomial j F x.1)) := by
  let D := Polynomial.derivative (slicePoly j F)
  have he (x : ℂ × (Fin d → ℂ)) : MvPolynomial.eval x.2
      (derivativeSlicePolynomial j F x.1) =
      ∑ k ∈ D.support, MvPolynomial.eval x.2 (D.coeff k) * x.1 ^ k := by
    change MvPolynomial.eval x.2 (D.eval (MvPolynomial.C x.1)) = _
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, map_pow, MvPolynomial.eval_C]
  simp_rw [he]
  exact continuous_finsetSum _ fun k _ =>
    ((mvPoly_eval_continuous (D.coeff k)).comp continuous_snd).mul (continuous_fst.pow k)

set_option maxHeartbeats 1000000 in
theorem derivativeSlicePolynomial_comp_measurable {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Ψ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Ψ (polydisc m)) (hΨ : MapsTo Ψ (polydisc m) (polydisc d))
    {V : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Ψ (ray u (radii (σ n)).val)) atTop (𝓝 (V u)))
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) :
    Measurable (fun u : ℂ => polyHardy p
      (fun z => MvPolynomial.eval (Ψ z) (derivativeSlicePolynomial j F u))) := by
  obtain ⟨hprob, _, hpush⟩ := pushforward_for_holomorphic_tests hd hΨ hσ ht
  let μ : Measure (Fin d → ℂ) := (torusMeasure m).map V
  letI : IsProbabilityMeasure μ := hprob
  haveI : SFinite μ := inferInstance
  have he (u : ℂ) : polyHardy p (fun z => MvPolynomial.eval (Ψ z)
      (derivativeSlicePolynomial j F u)) =
      ∫⁻ v, ‖MvPolynomial.eval v (derivativeSlicePolynomial j F u)‖ₑ ^ p
        ∂(torusMeasure m).map V := by
    have hdP := differentiable_mvPolynomial_eval (derivativeSlicePolynomial j F u)
    exact hpush p hp (fun v : Fin d → ℂ => MvPolynomial.eval v
      (derivativeSlicePolynomial j F u)) hdP.continuous hdP.differentiableOn
  let G := fun x : ℂ × (Fin d → ℂ) =>
    ‖MvPolynomial.eval x.2 (derivativeSlicePolynomial j F x.1)‖ₑ ^ p
  have hm : Measurable G := (derivativeSlicePolynomial_eval_joint j F).measurable.eNorm.pow_const p
  have hL : Measurable (fun u : ℂ => ∫⁻ v, G (u,v) ∂μ) :=
    Measurable.lintegral_prod_right' (ν := μ) hm
  rw [show (fun u => polyHardy p (fun z => MvPolynomial.eval (Ψ z)
      (derivativeSlicePolynomial j F u))) = (fun u => ∫⁻ v, G (u,v) ∂μ) from funext he]
  exact hL

theorem compactness_cell_integral_tendsto_zero {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Ψ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Ψ (polydisc m)) (hΨ : MapsTo Ψ (polydisc m) (polydisc d))
    {V : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Ψ (ray u (radii (σ n)).val)) atTop (𝓝 (V u)))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ P : MvPolynomial (Fin d) ℂ, polyHardy p (fun z => MvPolynomial.eval (Ψ z) P) ≤
      C * polyHardy p (fun w => MvPolynomial.eval w P))
    (hnull : ∀ P : ℕ → MvPolynomial (Fin d) ℂ, LocallyNullPolynomials P →
      (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ B) →
      Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (Ψ z) (P n))) atTop (𝓝 0))
    (j : Fin (d + 1)) (q : ℕ × ℤ × ℤ) (hq : q.2 ∈ activeMesh q.1)
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) (hQ : LocallyNullPolynomials Q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hQb : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) :
    Tendsto (fun n => ∫⁻ u in ball (cellCenter q) (scaleWidth q.1 / 4),
      polyHardy p (fun z => MvPolynomial.eval (Ψ z) (derivativeSlicePolynomial j (Q n) u))
        ∂areaMeasure) atTop (𝓝 0) := by
  let c := cellCenter q
  let t := scaleWidth q.1
  let ρ : ℝ := ‖c‖ + t / 4
  have ht0 : 0 < t := scaleWidth_pos _
  have hc := (cellCenter_mem_of_active hq).1
  have hdepth : t / 2 < 1 - ‖c‖ := hc.1
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  let U := ball c (t / 4)
  have hU (u : ℂ) (hu : u ∈ U) : ‖u‖ ≤ ρ := by
    have hh : ‖u - c‖ < t / 4 := by simpa [U, dist_eq_norm] using hu
    exact (norm_sub_norm_le u c).trans_lt hh |>.le |> fun h => by dsimp [ρ]; linarith
  obtain ⟨D, hD, hDb⟩ := derivativeSlicePolynomial_bounded hp hρ0 hρ1 j
  have hb (n : ℕ) (u : ℂ) (hu : u ∈ U) :
      polyHardy p (fun w => MvPolynomial.eval w (derivativeSlicePolynomial j (Q n) u)) ≤ D * B :=
    (hDb (Q n) u (hU u hu)).trans (mul_le_mul' le_rfl (hQb n))
  have hUfin : areaMeasure U ≠ ∞ := by
    unfold areaMeasure
    rw [smul_apply]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')
      (measure_ball_lt_top.ne)
  have hae : ∀ᵐ u ∂areaMeasure.restrict U, u ∈ U :=
    ae_restrict_mem (μ := areaMeasure) measurableSet_ball
  have h :=
    tendsto_lintegral_of_dominated_convergence (μ := areaMeasure.restrict U)
      (fun _ => C * (D * B))
      (fun n => derivativeSlicePolynomial_comp_measurable hp hd hΨ hσ ht j (Q n))
      (fun n => hae.mono fun u hu => (hbound _).trans (mul_le_mul' le_rfl (hb n u hu)))
      (by rw [lintegral_const, Measure.restrict_apply_univ]
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hD hB)) hUfin)
      (hae.mono fun u hu =>
        hnull _ (derivativeSlicePolynomial_locallyNull hQ j ((hU u hu).trans_lt hρ1))
          ⟨D * B, ENNReal.mul_ne_top hD hB, fun n => hb n u hu⟩)
  simpa only [lintegral_zero] using h

theorem windowTail_ennreal_tendsto_zero {q : ℝ≥0∞} (hq : q < 1) {a : ℝ → ℝ≥0∞}
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) (ham : Monotone a) (hafin : a 1 ≠ ∞)
    {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => ∑' k : ℕ, q ^ k * a (min ((2:ℝ)^k * scaleWidth n) 1) ^ β)
      atTop (𝓝 0) := by
  have hs : Tendsto scaleWidth atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hm (k : ℕ) :
      Tendsto (fun n => min ((2:ℝ)^k * scaleWidth n) 1) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x := (2:ℝ)^k)).mul hs).min
        (tendsto_const_nhds (x := (1:ℝ)))
    · exact Eventually.of_forall fun n =>
        lt_min (mul_pos (pow_pos (by norm_num : (0:ℝ) < 2) k) (scaleWidth_pos n)) zero_lt_one
  let F := fun n k => q ^ k * a (min ((2:ℝ)^k * scaleWidth n) 1) ^ β
  have hlim : ∀ k : ℕ, Tendsto (fun n => F n k) atTop (𝓝 0) := by
    intro k
    have h := ((ENNReal.continuous_rpow_const (y := β)).tendsto (0 : ℝ≥0∞)).comp
      (ha.comp (hm k))
    have hh : Tendsto (fun n => a (min ((2:ℝ)^k * scaleWidth n) 1) ^ β) atTop (𝓝 0) := by
      change Tendsto (fun n => a (min ((2:ℝ)^k * scaleWidth n) 1) ^ β)
        atTop (𝓝 ((0 : ℝ≥0∞) ^ β)) at h
      rwa [ENNReal.zero_rpow_of_pos hβ] at h
    have hqfin : q ^ k ≠ ∞ := ENNReal.pow_ne_top (ne_top_of_lt (hq.trans_le le_top))
    simpa only [F, mul_zero] using ENNReal.Tendsto.const_mul hh (Or.inr hqfin)
  let G : ℕ → ℝ≥0∞ := fun k => q ^ k * a 1 ^ β
  have hdom (n k : ℕ) : F n k ≤ G k :=
    mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ham (min_le_right _ _)) hβ.le)
  have hG : (∑' k : ℕ, G k) ≠ ∞ := by
    dsimp [G]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne')
      (ENNReal.rpow_ne_top_of_nonneg hβ.le hafin)
  have h := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℕ))
    G (fun _ => Measurable.of_discrete) (fun n => ae_of_all _ (hdom n))
    (by simpa only [lintegral_count] using hG) (ae_of_all _ hlim)
  simpa only [lintegral_zero, lintegral_count] using h

/-- The derivative term from one fixed mesh cell tends to zero when the reduced map
sends bounded locally null polynomial sequences to Hardy-null sequences. -/
theorem compactness_single_cell_tendsto_zero {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (j : Fin (d + 1)) (q : ℕ × ℤ × ℤ) (hq : q.2 ∈ activeMesh q.1)
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ P : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) P) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w P))
    (hnull : ∀ P : ℕ → MvPolynomial (Fin d) ℂ, LocallyNullPolynomials P →
      (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ B) →
      Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) (P n)))
        atTop (𝓝 0))
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) (hQ : LocallyNullPolynomials Q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hQb : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) :
    Tendsto (fun n =>
      ∫⁻ y : Torus m × Circle1,
        squareEnergy (areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2))
          ({z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell q.1 q.2}.indicator fun z =>
            deriv (fun w => Φ (ray y.1 w) j) z *
              deriv (fun u' => Polynomial.eval u'
                (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j (Q n))))
                (Φ (ray y.1 z) j)) ^ (p / 2) ∂coneProduct m) atTop (𝓝 0) := by
  let Ψ := fun z => j.removeNth (Φ z)
  let V := fun u => j.removeNth (W u)
  have hdproj : Differentiable ℂ (j.removeNth : (Fin (d + 1) → ℂ) → Fin d → ℂ) :=
    differentiable_pi.mpr fun i => differentiable_apply (j.succAbove i)
  have hdp : DifferentiableOn ℂ Ψ (polydisc m) := hdproj.comp_differentiableOn hd
  have hpmap : MapsTo Ψ (polydisc m) (polydisc d) :=
    fun _ hz i => hΦ hz (j.succAbove i)
  have htp : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Ψ (ray u (radii (σ n)).val)) atTop (𝓝 (V u)) :=
    ht.mono fun u hu => (hdproj.continuous.tendsto (W u)).comp hu
  have h := compactness_cell_integral_tendsto_zero hp hdp hpmap hσ htp hC hbound
    hnull j q hq Q hQ hB hQb
  obtain ⟨_, hμ, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  obtain ⟨D,hD,H⟩ := single_cell_slice_bound hp hd hΦ hσ ht hμ j q hq
  have hdlim := ENNReal.Tendsto.const_mul h (Or.inr hD)
  rw [mul_zero] at hdlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdlim
    (fun _ => zero_le) (fun n => H (Q n))

theorem compactness_slice_tail_bound {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0))
    (j : Fin (d + 1)) {B : ℝ≥0∞} (hB : B ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ F : MvPolynomial (Fin (d + 1)) ℂ,
      polyHardy p (fun w => MvPolynomial.eval w F) ≤ B →
      ∫⁻ y : Torus m × Circle1,
          squareEnergy (areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2))
            (({z ∈ unitDisc | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, Φ (ray y.1 z) j ∈ meshCell l ab}).indicator
              (fun z => deriv (fun w => Φ (ray y.1 w) j) z *
                deriv (fun u' => Polynomial.eval u'
                  (Polynomial.map (MvPolynomial.eval (j.removeNth (Φ (ray y.1 z)))) (slicePoly j F)))
                  (Φ (ray y.1 z) j))) ^ (p / 2) ∂coneProduct m ≤ ε := by
  let μ := (torusMeasure m).map W
  let a := fun s => oneCoordinateTestPowerConstant μ p s j
  obtain ⟨_, hμ, _⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hA := A1_of_lim_finite d m hp hd hΦ hσ ht hμ (finite_test_scale_of_tendsto_zero μ p hlim)
  have ha : a 1 ≠ ∞ := ne_top_of_le_ne_top hA (le_iSup (oneCoordinateTestPowerConstant μ p 1) j)
  have halim : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
    intro e he
    exact (hlim e he).mono fun s hs =>
      (le_iSup (oneCoordinateTestPowerConstant μ p s) j).trans hs
  obtain ⟨K, hK, H⟩ := mesh_countable_slice_bound hp hd hΦ hσ ht hμ j ha
  let r : ℝ := min (1 / 2) (p / 2)
  let L : ℕ := ⌈2 / r⌉₊ + 1
  have hr : 0 < r := lt_min (by norm_num) (half_pos hp)
  have hL : 1 < (L : ℝ) * r := by
    have h₁ := Nat.le_ceil (2 / r)
    have h₂ : 2 / r + 1 ≤ (L : ℝ) := by dsimp [L]; push_cast; linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ hr.le
    have h₄ : (2 / r + 1) * r = 2 + r := by field_simp [hr.ne']
    linarith
  let q : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(↑L * r - 1)))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (windowTail_geometric_ratio hL).2
  let T := fun n => ∑' k : ℕ, q ^ k * a (min ((2:ℝ)^k * scaleWidth n) 1) ^ (r / p)
  have ht0 : Tendsto T atTop (𝓝 0) :=
    windowTail_ennreal_tendsto_zero hq halim (oneCoordinateTestPowerConstant_mono μ hp.le hμ j)
      ha (div_pos hr hp)
  have hpower : Tendsto (fun n => T n ^ (p / r)) atTop (𝓝 0) := by
    have h := ((ENNReal.continuous_rpow_const (y := p / r)).tendsto (0 : ℝ≥0∞)).comp ht0
    change Tendsto (fun n => T n ^ (p / r)) atTop (𝓝 ((0 : ℝ≥0∞) ^ (p / r))) at h
    rwa [ENNReal.zero_rpow_of_pos (div_pos hp hr)] at h
  have hlimB : Tendsto (fun n => K * T n ^ (p / r) * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hpower (Or.inr hK)) (Or.inr hB)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hlimB ε hε)
  exact ⟨n₀, fun F hF => (H n₀ F).trans
    ((mul_le_mul' le_rfl hF).trans (hn₀ n₀ le_rfl))⟩

theorem finite_rpow_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i, v i) ^ p ≤ (Fintype.card ι : ℝ≥0∞) ^ p * ∑ i, v i ^ p := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hle : ∑ k, v k ≤ (Fintype.card ι : ℝ≥0∞) * v i :=
    (Finset.sum_le_sum fun k _ => hi k (Finset.mem_univ k)).trans_eq (by simp)
  exact (ENNReal.rpow_le_rpow hle hp).trans (by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
    exact mul_le_mul' le_rfl
      (Finset.single_le_sum (f := fun k => v k ^ p) (fun _ _ => zero_le) (Finset.mem_univ i)))

def compPartialDerivative {m d : ℕ} (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ)
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ)
    (u : Torus m) (z : ℂ) : ℂ :=
  deriv (fun w => Φ (ray u w) j) z *
    MvPolynomial.eval (j.removeNth (Φ (ray u z))) (derivativeSlicePolynomial j F (Φ (ray u z) j))

theorem compPartialDerivative_eq {m d : ℕ} (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ)
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ)
    (u : Torus m) (z : ℂ) :
    compPartialDerivative Φ j F u z =
      deriv (fun w => Φ (ray u w) j) z *
        deriv (fun w => ((slicePoly j F).map
          (MvPolynomial.eval (j.removeNth (Φ (ray u z))))).eval w) (Φ (ray u z) j) := by
  unfold compPartialDerivative
  rw [derivativeSlicePolynomial_eval]
  have he : (fun w => MvPolynomial.eval (j.insertNth w (j.removeNth (Φ (ray u z)))) F) =
      (fun w => ((slicePoly j F).map (MvPolynomial.eval (j.removeNth (Φ (ray u z))))).eval w) := by
    funext w
    exact (slicePoly_eval j F _).trans (by
      rw [Fin.removeNth_insertNth, Fin.insertNth_apply_same])
  rw [he]

def partialConePower {m d : ℕ} (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ)
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) (p : ℝ) (A : Set ℂ)
    (y : Torus m × Circle1) : ℝ≥0∞ :=
  squareEnergy (areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2))
    ({z ∈ unitDisc | Φ (ray y.1 z) j ∈ A}.indicator (compPartialDerivative Φ j F y.1)) ^ (p / 2)

set_option maxHeartbeats 700000 in
theorem partialConePower_measurable {m d : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (j : Fin (d + 1))
    (F : MvPolynomial (Fin (d + 1)) ℂ) (p : ℝ) {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable (partialConePower Φ j F p A) := by
  classical
  let X := (Torus m × Circle1) × ℂ
  let c : ℝ := 8 * (Real.pi + 1)
  let R := fun a : X => ray a.1.1 a.2
  have hR : Continuous R :=
    ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hD : MeasurableSet {a : X | a.2 ∈ unitDisc} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet.preimage continuous_snd.measurable
  let Ψ := {a : X | a.2 ∈ unitDisc}.piecewise (Φ ∘ R) (fun _ => 0)
  have hψ_cont : ContinuousOn (Φ ∘ R) {a : X | a.2 ∈ unitDisc} :=
    hd.continuousOn.comp hR.continuousOn (fun a ha => ray_maps a.1.1 ha)
  have hΨ : Measurable Ψ :=
    ContinuousOn.measurable_piecewise hψ_cont continuousOn_const hD
  let f := fun z => Φ z j
  have hlinear : Measurable (fun a : X => fderiv ℂ f (R a) (ray a.1.1 1)) := by
    have hc : Continuous (fun a : X => ray a.1.1 1) :=
      ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    have heval : Continuous (fun v : ((Fin m → ℂ) →L[ℂ] ℂ) × (Fin m → ℂ) => v.1 v.2) :=
      isBoundedBilinearMap_apply.continuous
    exact heval.measurable.comp (((measurable_fderiv ℂ f).comp hR.measurable).prodMk hc.measurable)
  have hpoly : Measurable (fun a : X => MvPolynomial.eval (j.removeNth (Ψ a))
      (derivativeSlicePolynomial j F (Ψ a j))) := by
    have hproj : Measurable (fun a : X => j.removeNth (Ψ a)) :=
      Measurable.of_eval fun i => (measurable_pi_apply (j.succAbove i)).comp hΨ
    have hval : Measurable (fun a : X => Ψ a j) := (measurable_pi_apply j).comp hΨ
    have hpair : Measurable (fun a : X => (Ψ a j, j.removeNth (Ψ a))) := hval.prodMk hproj
    let H₀ : ℂ × (Fin d → ℂ) → ℂ := fun x => MvPolynomial.eval x.2
      (derivativeSlicePolynomial j F x.1)
    have hm₀ : Measurable H₀ := (derivativeSlicePolynomial_eval_joint j F).measurable
    change Measurable (H₀ ∘ fun a : X => (Ψ a j, j.removeNth (Ψ a)))
    exact hm₀.comp hpair
  let H := fun a : X => ‖fderiv ℂ f (R a) (ray a.1.1 1) *
    MvPolynomial.eval (j.removeNth (Ψ a)) (derivativeSlicePolynomial j F (Ψ a j))‖ₑ ^ 2
  have hH : Measurable H := (hlinear.mul hpoly).eNorm.pow_const 2
  have hcone : MeasurableSet {a : X | a.2 ∈ cone c a.1.2} :=
    hD.inter (measurableSet_lt
      (continuous_snd.sub (continuous_boundaryPoint.comp (continuous_snd.comp continuous_fst))).norm.measurable
      (continuous_const.mul (continuous_const.sub continuous_snd.norm)).measurable)
  have hsel : MeasurableSet {a : X | Ψ a j ∈ A} := hA.preimage ((measurable_pi_apply j).comp hΨ)
  let G := ({a : X | a.2 ∈ cone c a.1.2} ∩ {a : X | Ψ a j ∈ A}).indicator H
  have hG : Measurable G := hH.indicator (hcone.inter hsel)
  haveI : SFinite areaMeasure := by unfold areaMeasure; infer_instance
  have hI := (Measurable.lintegral_prod_right' (ν := areaMeasure) hG).pow_const (p / 2)
  have hEq : ∀ y : Torus m × Circle1, partialConePower Φ j F p A y =
      (∫⁻ z : ℂ, G (y,z) ∂areaMeasure) ^ (p / 2) := by
   intro y
   unfold partialConePower squareEnergy
   congr 1
   rw [← lintegral_indicator (cone_measurable c y.2)]
   apply lintegral_congr
   intro z
   by_cases hz : z ∈ cone c y.2
   · rw [indicator_of_mem hz]
     have hΨeq : Ψ (y,z) = Φ (ray y.1 z) :=
       Set.piecewise_eq_of_mem {a : X | a.2 ∈ unitDisc} _ _ hz.1
     have hder : deriv (fun w => Φ (ray y.1 w) j) z =
         fderiv ℂ f (ray y.1 z) (ray y.1 1) := by
       have hj : Differentiable ℂ (fun w : Fin (d + 1) → ℂ => w j) := differentiable_apply j
       have hd' : DifferentiableOn ℂ f (polydisc m) := hj.comp_differentiableOn hd
       exact slice_deriv_eq hd' y.1 hz.1
     by_cases hmem : Φ (ray y.1 z) j ∈ A
     · have h1 : z ∈ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ A} := ⟨hz.1, hmem⟩
       have h2 : (y,z) ∈ {a : X | a.2 ∈ cone c a.1.2} ∩ {a : X | Ψ a j ∈ A} :=
         ⟨hz, by change Ψ (y,z) j ∈ A; rwa [hΨeq]⟩
       dsimp only [G]
       rw [indicator_of_mem h1, indicator_of_mem h2]
       simp only [H, hΨeq, compPartialDerivative, hder, R]
     · have h1 : z ∉ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ A} := fun h => hmem h.2
       have h2 : (y,z) ∉ {a : X | a.2 ∈ cone c a.1.2} ∩ {a : X | Ψ a j ∈ A} :=
         fun h => hmem (show Φ (ray y.1 z) j ∈ A from by
           rw [← hΨeq]; exact h.2)
       dsimp only [G]
       rw [indicator_of_notMem h1, indicator_of_notMem h2]
       simp
   · have h2 : (y,z) ∉ {a : X | a.2 ∈ cone c a.1.2} ∩ {a : X | Ψ a j ∈ A} :=
       fun h => hz h.1
     dsimp only [G]
     rw [indicator_of_notMem hz, indicator_of_notMem h2]
  rw [funext hEq]
  exact hI

theorem compPartialDerivative_masked_measurable {m d : ℕ}
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ} (hd : DifferentiableOn ℂ Φ (polydisc m))
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) (u : Torus m)
    {A : Set ℂ} (hA : MeasurableSet A) :
    Measurable ({z ∈ unitDisc | Φ (ray u z) j ∈ A}.indicator (compPartialDerivative Φ j F u)) := by
  classical
  let V := unitDisc.piecewise (fun z => Φ (ray u z)) (fun _ => 0)
  have hdisc : MeasurableSet unitDisc := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hψ : ContinuousOn (fun z => Φ (ray u z)) unitDisc :=
    hd.continuousOn.comp (ray_joint.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz => ray_maps u hz)
  have hV : Measurable V := ContinuousOn.measurable_piecewise hψ continuousOn_const hdisc
  let h := fun z => V z j
  let v := fun z => j.removeNth (V z)
  have hm : Measurable h := (measurable_pi_apply j).comp hV
  have hv : Measurable v := Measurable.of_eval fun i => (measurable_pi_apply (j.succAbove i)).comp hV
  have hG : Measurable (fun z => MvPolynomial.eval (v z) (derivativeSlicePolynomial j F (h z))) := by
    let G := fun x : ℂ × (Fin d → ℂ) => MvPolynomial.eval x.2 (derivativeSlicePolynomial j F x.1)
    have hG : Measurable G := (derivativeSlicePolynomial_eval_joint j F).measurable
    change Measurable (G ∘ fun z => (h z, v z))
    exact hG.comp (hm.prodMk hv)
  have hsel : MeasurableSet {z ∈ unitDisc | Φ (ray u z) j ∈ A} := by
    have he : {z ∈ unitDisc | Φ (ray u z) j ∈ A} = unitDisc ∩ h ⁻¹' A := by
      ext z
      by_cases hz : z ∈ unitDisc <;> simp [h, V, hz]
    rw [he]
    exact hdisc.inter (hA.preimage hm)
  let g := fun z => deriv (fun w => Φ (ray u w) j) z *
    MvPolynomial.eval (v z) (derivativeSlicePolynomial j F (h z))
  have hg : Measurable g := (measurable_deriv _).mul hG
  have he : {z ∈ unitDisc | Φ (ray u z) j ∈ A}.indicator (compPartialDerivative Φ j F u) =
      {z ∈ unitDisc | Φ (ray u z) j ∈ A}.indicator g := by
    apply Set.indicator_congr
    intro z hz
    simp only [g, v, h, V, Set.piecewise_eq_of_mem _ _ _ hz.1, compPartialDerivative]
  rw [he]
  exact hg.indicator hsel

set_option maxHeartbeats 2400000 in
theorem partialConePower_mesh_decomposition {m d : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    (j : Fin (d + 1)) (F : MvPolynomial (Fin (d + 1)) ℂ) {p : ℝ} (hp : 0 < p)
    (n₀ : ℕ) :
    let S := (Finset.range n₀).biUnion (fun l => (activeMesh l).image (fun ab => (l, ab)))
    let T : Set ℂ := {w | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, w ∈ meshCell l ab}
    (∫⁻ y, partialConePower Φ j F p univ y ∂coneProduct m) ≤
      (2 : ℝ≥0∞) ^ (p / 2) *
        ((∫⁻ y, partialConePower Φ j F p T y ∂coneProduct m) +
          (↑(S.card + 1) : ℝ≥0∞) ^ (p / 2) *
            ∑ q ∈ S, ∫⁻ y, partialConePower Φ j F p (meshCell q.1 q.2) y ∂coneProduct m) := by
  classical
  intro S T
  have hT : MeasurableSet T := by
    have he : T = ⋃ l : ℕ, ⋃ _ : n₀ ≤ l, ⋃ ab : ℤ × ℤ, ⋃ _ : ab ∈ activeMesh l, meshCell l ab := by
      ext w
      simp [T]
    rw [he]
    exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun ab => MeasurableSet.iUnion fun _ => measurableSet_meshCell l ab
  let K : ℝ≥0∞ := (↑(S.card + 1) : ℝ≥0∞) ^ (p / 2)
  have hK : K ≠ ∞ := by unfold K; finiteness
  have hhead (q : ℕ × ℤ × ℤ) : Measurable (partialConePower Φ j F p (meshCell q.1 q.2)) :=
    partialConePower_measurable hd j F p (measurableSet_meshCell _ _)
  have htail : Measurable (partialConePower Φ j F p T) := partialConePower_measurable hd j F p hT
  have hpoint (y : Torus m × Circle1) :
      partialConePower Φ j F p univ y ≤ (2 : ℝ≥0∞) ^ (p / 2) *
        (partialConePower Φ j F p T y + K * ∑ q ∈ S, partialConePower Φ j F p (meshCell q.1 q.2) y) := by
    let M := fun A : Set ℂ => fun z : ℂ =>
      ‖({z ∈ unitDisc | Φ (ray y.1 z) j ∈ A}.indicator (compPartialDerivative Φ j F y.1)) z‖ₑ ^ 2
    let D := areaMeasure.restrict (cone (8 * (Real.pi + 1)) y.2)
    have hmeas (A : Set ℂ) (ha : MeasurableSet A) : AEMeasurable (M A) D := by
      exact ((compPartialDerivative_masked_measurable hd j F y.1 ha).eNorm.pow_const 2).aemeasurable
    let J := fun (q : ℕ × ℤ × ℤ) => M (meshCell q.1 q.2)
    have hJ (q : ℕ × ℤ × ℤ) : AEMeasurable (J q) D := hmeas _ (measurableSet_meshCell _ _)
    have hsum : (∫⁻ z, M univ z ∂D) ≤ (∫⁻ z, M T z ∂D) +
        ∑ q ∈ S, ∫⁻ z, J q z ∂D := by
      have e₁ := lintegral_finsetSum' (μ := D) (f := J) S (fun q _ => hJ q)
      have e₂ := lintegral_add_left' (hmeas T hT) (fun z => ∑ q ∈ S, J q z)
      rw [← e₁, ← e₂]
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ unitDisc
      · obtain ⟨l, ab, hab, hw⟩ := mem_activeMesh_exists (hΦ (ray_maps y.1 hz) j)
        rw [show M univ z = ‖compPartialDerivative Φ j F y.1 z‖ₑ ^ 2 by
          exact congrArg (fun v : ℂ => ‖v‖ₑ ^ 2) (indicator_of_mem (show z ∈ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ (Set.univ : Set ℂ)}
            from ⟨hz, mem_univ _⟩) _)]
        by_cases hl : n₀ ≤ l
        · exact (le_of_eq (congrArg (fun v : ℂ => ‖v‖ₑ ^ 2)
            (indicator_of_mem (show z ∈ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ T}
              from ⟨hz, l, hl, ab, hab, hw⟩) _)).symm).trans le_self_add
        · have hs : (l, ab) ∈ S :=
            Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr (lt_of_not_ge hl),
              Finset.mem_image.mpr ⟨ab, hab, rfl⟩⟩
          have he : M (meshCell l ab) z = ‖compPartialDerivative Φ j F y.1 z‖ₑ ^ 2 :=
            congrArg (fun v : ℂ => ‖v‖ₑ ^ 2) (indicator_of_mem (show z ∈ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ meshCell l ab}
              from ⟨hz, hw⟩) _)
          have hn : J (l,ab) z ≤ ∑ q ∈ S, J q z :=
            Finset.single_le_sum (f := fun q => J q z) (fun q _ => (zero_le : 0 ≤ J q z)) hs
          calc
            _ = J (l,ab) z := he.symm
            _ ≤ ∑ q ∈ S, J q z := hn
            _ ≤ M T z + ∑ q ∈ S, J q z := le_add_self
      · change ‖({z ∈ unitDisc | Φ (ray y.1 z) j ∈ (Set.univ : Set ℂ)}.indicator
          (compPartialDerivative Φ j F y.1)) z‖ₑ ^ 2 ≤ _
        rw [indicator_of_notMem (show z ∉ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ (Set.univ : Set ℂ)}
          from fun h => hz h.1)]
        simp
    let g : Option {q : ℕ × ℤ × ℤ // q ∈ S} → ℝ≥0∞ := fun q =>
      match q with
      | none => 0
      | some k => ∫⁻ z, M (meshCell k.val.1 k.val.2) z ∂D
    have hα : 0 ≤ p / 2 := by positivity
    have hg := ENNReal.rpow_le_rpow hsum hα
    have hopt (f : (ℕ × ℤ × ℤ) → ℝ≥0∞) :
        ∑ q : S, f q = ∑ q ∈ S, f q :=
      (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm
    have hsump : (∑ q, g q) = ∑ q ∈ S, ∫⁻ z, M (meshCell q.1 q.2) z ∂D := by
      rw [Fintype.sum_option]
      simpa only [g, zero_add] using hopt (fun q => ∫⁻ z, M (meshCell q.1 q.2) z ∂D)
    have hsump' : (∑ q, g q ^ (p / 2)) =
        ∑ q ∈ S, partialConePower Φ j F p (meshCell q.1 q.2) y := by
      rw [Fintype.sum_option]
      simpa only [g, ENNReal.zero_rpow_of_pos (half_pos hp), zero_add, M, D,
        partialConePower, squareEnergy] using
        hopt (fun q => partialConePower Φ j F p (meshCell q.1 q.2) y)
    have hp' := finite_rpow_sum_bound g hα
    rw [hsump, hsump'] at hp'
    have hheadBound : (∑ q ∈ S, ∫⁻ z, M (meshCell q.1 q.2) z ∂D) ^ (p / 2) ≤
        K * ∑ q ∈ S, partialConePower Φ j F p (meshCell q.1 q.2) y := by
      simpa only [Fintype.card_option, Fintype.card_coe, K] using hp'
    exact hg.trans ((ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hα).trans
      (mul_le_mul' le_rfl (add_le_add le_rfl hheadBound)))
  refine (lintegral_mono hpoint).trans_eq ?_
  have h2 : (2 : ℝ≥0∞) ^ (p / 2) ≠ ∞ := by finiteness
  rw [lintegral_const_mul' _ _ h2, lintegral_add_left' htail.aemeasurable _,
    lintegral_const_mul' _ _ hK, lintegral_finsetSum' _ (fun q _ => (hhead q).aemeasurable)]

set_option maxHeartbeats 1200000 in
theorem slicedArea_compPartialDerivative_bound {m d : ℕ}
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) {p : ℝ} (hp : 0 < p)
    (F : MvPolynomial (Fin (d + 1)) ℂ) :
    slicedArea p (8 * (Real.pi + 1)) (fun z => MvPolynomial.eval (Φ z) F) ≤
      (((d + 1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (p / 2) * (d + 1 : ℝ≥0∞) ^ (p / 2)) *
        ∑ j : Fin (d + 1), ∫⁻ y, partialConePower Φ j F p univ y ∂coneProduct m := by
  classical
  let c : ℝ := 8 * (Real.pi + 1)
  let G := fun z => MvPolynomial.eval (Φ z) F
  have hdG := (differentiable_mvPolynomial_eval F).comp_differentiableOn hd
  have hmc := (cone_energy_measurable hdG c).pow_const (p / 2)
  have he : slicedArea p c G = ∫⁻ y : Torus m × Circle1,
      coneEnergyAt c y.1 y.2 G ^ (p / 2) ∂coneProduct m := by
    exact (lintegral_prod (fun y : Torus m × Circle1 => coneEnergyAt c y.1 y.2 G ^ (p/2))
      hmc.aemeasurable).symm
  let D := (d + 1 : ℝ≥0∞)
  have hD : D ^ (2:ℝ) ≠ ∞ := by unfold D; finiteness
  let K := (D ^ (2:ℝ)) ^ (p / 2) * D ^ (p / 2)
  have hK : K ≠ ∞ := by unfold K D; finiteness
  have hpt (y : Torus m × Circle1) : coneEnergyAt c y.1 y.2 G ^ (p / 2) ≤
      K * ∑ j : Fin (d + 1), partialConePower Φ j F p univ y := by
    let ν := areaMeasure.restrict (cone c y.2)
    let t := fun j => ({z ∈ unitDisc | Φ (ray y.1 z) j ∈ (Set.univ : Set ℂ)}.indicator
      (compPartialDerivative Φ j F y.1))
    have hT (j : Fin (d + 1)) : AEMeasurable (fun z => ‖t j z‖ₑ ^ 2) ν := by
      have hm : Measurable (t j) := compPartialDerivative_masked_measurable hd j F y.1 MeasurableSet.univ
      exact (hm.eNorm.pow_const 2).aemeasurable
    have hcE : coneEnergyAt c y.1 y.2 G ≤ D ^ (2:ℝ) *
        ∑ j : Fin (d + 1), squareEnergy ν (t j) := by
      unfold coneEnergyAt squareEnergy
      change (∫⁻ z, ‖deriv (slice G y.1) z‖ₑ ^ 2 ∂ν) ≤ _
      rw [← lintegral_finsetSum' _ (fun j _ => hT j), ← lintegral_const_mul' _ _ hD]
      refine setLIntegral_mono' (cone_measurable c _) fun z hz => ?_
      have hder : deriv (slice G y.1) z = ∑ j : Fin (d + 1), t j z := by
        have h := mvPoly_comp_slice_deriv hd y.1 hz.1 F
        have hj (j : Fin (d + 1)) : t j z = compPartialDerivative Φ j F y.1 z :=
          indicator_of_mem (show z ∈ {z ∈ unitDisc | Φ (ray y.1 z) j ∈ (Set.univ : Set ℂ)}
            from ⟨hz.1, mem_univ _⟩) _
        simp only [hj, compPartialDerivative_eq]
        exact h
      rw [hder]
      have ht := pow_le_pow_left' (eNorm_sum_le Finset.univ (fun j => t j z)) 2
      apply ht.trans
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, D, ENNReal.rpow_two] using
        finite_rpow_sum_bound (fun j : Fin (d + 1) => ‖t j z‖ₑ) (show 0 ≤ (2:ℝ) by norm_num)
    calc
      _ ≤ (D ^ (2:ℝ) * ∑ j : Fin (d + 1), squareEnergy ν (t j)) ^ (p / 2) :=
        ENNReal.rpow_le_rpow hcE (by positivity)
      _ ≤ _ := by
        dsimp only [K]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
        exact mul_le_mul' le_rfl (by
          simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, D, partialConePower] using
            finite_rpow_sum_bound (fun j : Fin (d + 1) => squareEnergy ν (t j)) (half_pos hp).le)
  change slicedArea p c G ≤ K * _
  rw [he]
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul' _ _ hK, lintegral_finsetSum' _ fun j _ =>
    (partialConePower_measurable hd j F p MeasurableSet.univ).aemeasurable]

set_option maxHeartbeats 1200000 in
theorem compactness_partialConePower_tendsto_zero {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hlim : Tendsto (oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p)
      (𝓝[>] 0) (𝓝 0))
    (j : Fin (d + 1)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ P : MvPolynomial (Fin d) ℂ,
      polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) P) ≤
        C * polyHardy p (fun w => MvPolynomial.eval w P))
    (hnull : ∀ P : ℕ → MvPolynomial (Fin d) ℂ, LocallyNullPolynomials P →
      (∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, polyHardy p (fun w => MvPolynomial.eval w (P n)) ≤ B) →
      Tendsto (fun n => polyHardy p (fun z => MvPolynomial.eval (j.removeNth (Φ z)) (P n)))
        atTop (𝓝 0))
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ) (hQ : LocallyNullPolynomials Q)
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hQb : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) :
    Tendsto (fun n => ∫⁻ y, partialConePower Φ j (Q n) p univ y ∂coneProduct m)
      atTop (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let K := (2 : ℝ≥0∞) ^ (p / 2)
  have hK : K ≠ ∞ := by unfold K; finiteness
  have hK0 : K ≠ 0 := by unfold K; positivity
  let δ := (K * 2)⁻¹ * ε
  have hK2 : K * 2 ≠ ∞ := ENNReal.mul_ne_top hK (by simp)
  have hK20 : K * 2 ≠ 0 := mul_ne_zero hK0 (by simp)
  have hδ : 0 < δ := pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.inv_ne_zero.mpr hK2) hε.ne')
  obtain ⟨n₀, H⟩ := compactness_slice_tail_bound hp hd hΦ hσ ht hlim j hB hδ
  let S := (Finset.range n₀).biUnion (fun l => (activeMesh l).image (fun ab => (l, ab)))
  let T : Set ℂ := {w | ∃ l ≥ n₀, ∃ ab ∈ activeMesh l, w ∈ meshCell l ab}
  let D := (↑(S.card + 1) : ℝ≥0∞) ^ (p / 2)
  have hD : D ≠ ∞ := by unfold D; finiteness
  have hsmall (n : ℕ) : ∫⁻ y, partialConePower Φ j (Q n) p T y ∂coneProduct m ≤ δ := by
    have he (u : Torus m) : compPartialDerivative Φ j (Q n) u = _ :=
      funext (compPartialDerivative_eq Φ j (Q n) u)
    dsimp only [partialConePower, T]
    simp only [he]
    exact H (Q n) (hQb n)
  have hhead (q : ℕ × ℤ × ℤ) (hq : q ∈ S) :
      Tendsto (fun n => ∫⁻ y, partialConePower Φ j (Q n) p (meshCell q.1 q.2) y ∂coneProduct m)
        atTop (𝓝 0) := by
    obtain ⟨l, _, h⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp h
    have he (n : ℕ) (u : Torus m) : compPartialDerivative Φ j (Q n) u = _ :=
      funext (compPartialDerivative_eq Φ j (Q n) u)
    dsimp only [partialConePower]
    simp only [he]
    exact compactness_single_cell_tendsto_zero hp hd hΦ hσ ht j (l,ab) hab hC hbound
      hnull Q hQ hB hQb
  have hsum := tendsto_finsetSum S (fun q hq => hhead q hq)
  simp only [Finset.sum_const_zero] at hsum
  have hweighted := ENNReal.Tendsto.const_mul hsum (Or.inr hD)
  rw [mul_zero] at hweighted
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hweighted δ hδ] with n hn
  have h := partialConePower_mesh_decomposition hd hΦ j (Q n) hp n₀
  change (∫⁻ y, partialConePower Φ j (Q n) p univ y ∂coneProduct m) ≤
    K * ((∫⁻ y, partialConePower Φ j (Q n) p T y ∂coneProduct m) +
      D * ∑ q ∈ S, ∫⁻ y, partialConePower Φ j (Q n) p (meshCell q.1 q.2) y ∂coneProduct m) at h
  refine h.trans ((mul_le_mul' le_rfl (add_le_add (hsmall n) hn)).trans_eq ?_)
  change K * ((K * 2)⁻¹ * ε + (K * 2)⁻¹ * ε) = ε
  rw [← two_mul, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hK20 hK2, one_mul]

end

end PolydiscLean
