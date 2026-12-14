import PolydiscLean.TheoremAll
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries

open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology

namespace PolydiscLean

noncomputable section

theorem multilinear_diagonal_eval_polynomial {d n : ℕ}
    (L : ContinuousMultilinearMap ℂ (fun _ : Fin n => Fin d → ℂ) ℂ) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ w, MvPolynomial.eval w P = L (fun _ => w) := by
  classical
  let e : Fin d → Fin d → ℂ := fun j => Pi.single j (1 : ℂ)
  let P : MvPolynomial (Fin d) ℂ := ∑ a : Fin n → Fin d,
    MvPolynomial.C (L (fun i => e (a i))) * ∏ i : Fin n, MvPolynomial.X (a i)
  refine ⟨P, fun w => ?_⟩
  have h : (∑ j : Fin d, w j • e j) = w := by
    ext k
    simp [e, Pi.single_apply]
  have he := L.toMultilinearMap.map_sum (fun (_ : Fin n) (j : Fin d) => w j • e j)
  simp only [h] at he
  unfold P
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  calc
    _ = ∑ a : Fin n → Fin d, L.toMultilinearMap (fun i => w (a i) • e (a i)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]
      rfl
    _ = _ := he.symm

theorem polydisc_line_series {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {P : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ} (hP : HasFPowerSeriesAt f P 0)
    (hf : DifferentiableOn ℂ f (polydisc d)) {w : Fin d → ℂ}
    (hw : w ∈ closedPolydisc d) {R : NNReal} (hR : 0 < R) (hR1 : (R : ℝ) < 1) :
    let g : ℂ → ℂ := fun z => f (z • w)
    P.compContinuousLinearMap ((ContinuousLinearMap.id ℂ ℂ).smulRight w) =
      cauchyPowerSeries g 0 R := by
  intro g
  let u := (ContinuousLinearMap.id ℂ ℂ).smulRight w
  have hu (z : ℂ) : u z = z • w := rfl
  have hd : DifferentiableOn ℂ g (Metric.closedBall 0 (R : ℝ)) := by
    apply hf.comp u.differentiable.differentiableOn
    intro z hz j
    change ‖z * w j‖ < 1
    rw [norm_mul]
    have hz' : ‖z‖ ≤ (R : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact ((mul_le_mul_of_nonneg_left (hw j) (norm_nonneg z)).trans_eq (mul_one ‖z‖)).trans_lt
      (hz'.trans_lt hR1)
  have hP' : HasFPowerSeriesAt f P (u 0) := by rw [map_zero]; exact hP
  exact (hP'.compContinuousLinearMap (u := u)).eq_formalMultilinearSeries
    (hd.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt

theorem holomorphic_dilation_uniform_mvPolynomial {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (polydisc d)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ P : ℕ → MvPolynomial (Fin d) ℂ,
      TendstoUniformlyOn (fun n w => MvPolynomial.eval w (P n))
        (fun w => f ((ρ : ℂ) • w)) atTop (closedPolydisc d) := by
  classical
  have hz : (0 : Fin d → ℂ) ∈ polydisc d := fun j => by simp
  obtain ⟨L,hL⟩ := hf 0 hz
  have hfd : DifferentiableOn ℂ f (polydisc d) :=
    fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  obtain ⟨R,hρR,hR1⟩ := exists_between hρ1
  let R' : NNReal := ⟨R, (hρ0.trans hρR.le)⟩
  have hR : 0 < R := hρ0.trans_lt hρR
  have hR' : 0 < R' := hR
  let S := {w : Fin d → ℂ | ∀ j, ‖w j‖ ≤ R}
  have hS : IsCompact S := by
    have he : S = (Set.univ.pi fun _ : Fin d => Metric.closedBall (0:ℂ) R) := by
      ext w
      simp [S, Set.mem_pi, Metric.mem_closedBall]
    rw [he]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hSsub : S ⊆ polydisc d := fun _ hw j => (hw j).trans_lt hR1
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSsub)
  let D := fun n (w : Fin d → ℂ) => L n (fun _ => (ρ : ℂ) • w)
  have hD (w : Fin d → ℂ) (hw : w ∈ closedPolydisc d) :
      HasSum (fun n => D n w) (f ((ρ : ℂ) • w)) ∧
        ∀ n, ‖D n w‖ ≤ |C| * (ρ / R) ^ n := by
    let u := (ContinuousLinearMap.id ℂ ℂ).smulRight w
    let g := fun z : ℂ => f (z • w)
    have hmaps : MapsTo u (Metric.closedBall 0 R) S := by
      intro z hz j
      change ‖z * w j‖ ≤ R
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg z) (hw j)).trans
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    have hd : DifferentiableOn ℂ g (Metric.closedBall 0 (R' : ℝ)) :=
      hfd.comp u.differentiable.differentiableOn (fun z hz => hSsub (hmaps hz))
    have hp' := hd.hasFPowerSeriesOnBall hR'
    have hident : L.compContinuousLinearMap u = cauchyPowerSeries g 0 R' :=
      polydisc_line_series hL hfd hw hR' hR1
    have he (n : ℕ) : D n w = cauchyPowerSeries g 0 R' n (fun _ => (ρ : ℂ)) := by
      rw [← hident]
      rfl
    have hmem : (ρ : ℂ) ∈ Metric.eball 0 (R' : ℝ≥0∞) := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hρ0]
      exact hρR
    have hs := hp'.hasSum hmem
    refine ⟨by simpa only [zero_add, ← he] using hs, fun n => ?_⟩
    have hgBound (θ : ℝ) : ‖g (circleMap 0 R θ)‖ ≤ |C| :=
      (hC _ (hmaps (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le _)))).trans (le_abs_self C)
    have hcont : Continuous (fun θ : ℝ => ‖g (circleMap 0 R θ)‖) :=
      ((hd.continuousOn.comp_continuous (continuous_circleMap _ _)
        (fun θ => sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le _)))).norm
    have hint : (∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap 0 R θ)‖) ≤
        ∫ _θ : ℝ in 0..2 * Real.pi, |C| :=
      intervalIntegral.integral_mono_on Real.two_pi_pos.le (hcont.intervalIntegrable _ _)
        intervalIntegrable_const (fun θ _ => hgBound θ)
    have hcoef : ‖cauchyPowerSeries g 0 R n‖ ≤ |C| * R⁻¹ ^ n := by
      apply (norm_cauchyPowerSeries_le _ _ _ _).trans
      rw [abs_of_pos hR]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]
    rw [he]
    have hnorm : ‖(ρ : ℂ)‖ = ρ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    calc
      _ ≤ ‖cauchyPowerSeries g 0 (R' : ℝ) n‖ * ρ ^ n := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hnorm] using
          (cauchyPowerSeries g 0 R' n).le_opNorm (fun _ => (ρ : ℂ))
      _ ≤ (|C| * R⁻¹ ^ n) * ρ ^ n := mul_le_mul_of_nonneg_right
        (show ‖cauchyPowerSeries g 0 R' n‖ ≤ |C| * R⁻¹ ^ n from hcoef) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring
  have hs : Summable (fun n : ℕ => |C| * (ρ / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hρ0 hR.le) ((div_lt_one hR).mpr hρR)).mul_left _
  have hlim := tendstoUniformlyOn_tsum_nat hs (fun n w hw => (hD w hw).2 n)
  have hlim' : TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, D n w)
      (fun w => f ((ρ : ℂ) • w)) atTop (closedPolydisc d) :=
    hlim.congr_right (fun w hw => (hD w hw).1.tsum_eq)
  let uρ := (ρ : ℂ) • ContinuousLinearMap.id ℂ (Fin d → ℂ)
  choose A hA using fun n => multilinear_diagonal_eval_polynomial ((L n).compContinuousLinearMap (fun _ => uρ))
  refine ⟨fun N => ∑ n ∈ Finset.range N, A n, ?_⟩
  simpa only [map_sum, hA, D, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    uρ, smul_apply, ContinuousLinearMap.id_apply] using hlim'

theorem polyHardy_le_of_pointwise_limit {m : ℕ} {p : ℝ}
    {F : ℕ → (Fin m → ℂ) → ℂ} {f : (Fin m → ℂ) → ℂ} {C : ℝ≥0∞}
    (hF : ∀ n, ContinuousOn (F n) (polydisc m))
    (hlim : ∀ z ∈ polydisc m, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hC : ∀ᶠ n in atTop, polyHardy p (F n) ≤ C) :
    polyHardy p f ≤ C := by
  apply iSup_le
  intro r
  let G := fun n (u : Torus m) => ‖F n (ray u r.val)‖ₑ ^ p
  have hm (n : ℕ) : Measurable (G n) :=
    (((hF n).comp_continuous (continuous_ray_radius r) (fun u => ray_radius_mem u r)).measurable.eNorm).pow_const _
  have hlim_eq (u : Torus m) :
      Filter.liminf (fun n => G n u) atTop = ‖f (ray u r.val)‖ₑ ^ p := by
    have hc := ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp
      ((hlim _ (ray_radius_mem u r)).eNorm)
    exact hc.liminf_eq
  calc
    _ = ∫⁻ u, Filter.liminf (fun n => G n u) atTop ∂torusMeasure m :=
      lintegral_congr fun u => (hlim_eq u).symm
    _ ≤ Filter.liminf (fun n => ∫⁻ u, G n u ∂torusMeasure m) atTop :=
      lintegral_liminf_le hm
    _ ≤ C := by
      refine liminf_le_of_le (by isBoundedDefault) (fun b hb => ?_)
      obtain ⟨n, hn, hn'⟩ := (hb.and hC).exists
      exact hn.trans ((le_iSup (fun s : Radius => ∫⁻ u, ‖F n (ray u s.val)‖ₑ ^ p ∂torusMeasure m) r).trans hn')

theorem polyHardy_comp_le_of_analytic {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin d → ℂ} (hcΦ : ContinuousOn Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d)) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hpoly : ∀ Q : MvPolynomial (Fin d) ℂ, polyHardy p (fun z => MvPolynomial.eval (Φ z) Q) ≤
      C * polyHardy p (fun w => MvPolynomial.eval w Q))
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d)) :
    polyHardy p (f ∘ Φ) ≤ C * polyHardy p f := by
  let D := fun n (w : Fin d → ℂ) => f (((radii n).val : ℂ) • w)
  have hmaps (r : Radius) : MapsTo (fun w : Fin d → ℂ => (r.val : ℂ) • w)
      (polydisc d) (polydisc d) := by
    intro w hw j
    change ‖(r.val : ℂ) * w j‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
    exact ((mul_le_mul_of_nonneg_left (hw j).le r.property.1.le).trans_eq (mul_one _)).trans_lt r.property.2
  have hc (n : ℕ) : ContinuousOn (D n) (polydisc d) :=
    hf.continuousOn.comp (continuous_const_smul _).continuousOn (hmaps (radii n))
  have hbound (n : ℕ) : polyHardy p (D n ∘ Φ) ≤ C * polyHardy p f := by
    obtain ⟨Q,hQ⟩ := holomorphic_dilation_uniform_mvPolynomial hf (radii n).property.1.le
      (radii n).property.2
    refine (polyHardy_comp_le_of_uniform_mvPoly hp hΦ hcΦ hC hpoly (hc n) ?_).trans
      (mul_le_mul' le_rfl (polyHardy_dilation_le (radii n).property.1 (radii n).property.2.le f))
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hQ ε hε)
    refine ⟨Q N, fun w hw => ?_⟩
    simpa only [D, dist_eq_norm] using (hN N le_rfl w (fun j => (hw j).le)).le
  refine polyHardy_le_of_pointwise_limit (F := fun n => D n ∘ Φ)
    (fun n => (hc n).comp hcΦ hΦ) ?_ (Eventually.of_forall hbound)
  intro z hz
  have hρ : Tendsto (fun n => ((radii n).val : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp radii_tendsto
  have hw := hΦ hz
  have hc' := (hf.continuousOn _ hw).continuousAt ((isOpen_polydisc d).mem_nhds hw)
  have ht : Tendsto (fun n => ((radii n).val : ℂ) • Φ z) atTop (𝓝 (Φ z)) := by
    simpa only [one_smul] using hρ.smul (tendsto_const_nhds (x := Φ z))
  exact hc'.tendsto.comp ht

theorem polydisc_radial_dilation_tendsto {d : ℕ} (w : Fin d → ℂ) :
    Tendsto (fun n => ((radii n).val : ℂ) • w) atTop (𝓝 w) := by
  have hρ : Tendsto (fun n => ((radii n).val : ℂ)) atTop (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp radii_tendsto
  simpa only [one_smul] using hρ.smul (tendsto_const_nhds (x := w))

theorem holomorphic_unit_polynomial_approx {d : ℕ} {p : ℝ} (hp : 0 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f (polydisc d))
    (hclf : polyHardy p f ≤ 1) :
    ∃ Q : ℕ → MvPolynomial (Fin d) ℂ,
      (∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ (2 : ℝ≥0∞) ^ p * 2) ∧
      ∀ w ∈ polydisc d, Tendsto (fun n => MvPolynomial.eval w (Q n)) atTop (𝓝 (f w)) := by
  let r : ℕ → ℝ := fun n => (radii n).val
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  let D := fun n (w : Fin d → ℂ) => f ((r n : ℂ) • w)
  have hQ (n : ℕ) : ∃ Q : MvPolynomial (Fin d) ℂ, ∀ w ∈ closedPolydisc d,
      ‖D n w - MvPolynomial.eval w Q‖ ≤ ε n := by
    obtain ⟨Q, hQ⟩ := holomorphic_dilation_uniform_mvPolynomial hf (radii n).property.1.le
      (radii n).property.2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hQ
      (ε n) (by dsimp [ε]; positivity))
    exact ⟨Q N, fun w hw => by simpa only [D, r, dist_eq_norm] using (hN N le_rfl w hw).le⟩
  choose Q hQ using hQ
  refine ⟨Q, fun n => ?_, fun w hw => ?_⟩
  · have hc : ContinuousOn (D n) (polydisc d) := by
      apply hf.continuousOn.comp (continuous_const_smul _).continuousOn
      intro w hw j
      change ‖(r n : ℂ) * w j‖ < 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radii n).property.1]
      exact (mul_le_of_le_one_right (radii n).property.1.le (hw j).le).trans_lt (radii n).property.2
    have hD : polyHardy p (D n) ≤ 1 :=
      (polyHardy_dilation_le (radii n).property.1 (radii n).property.2.le f).trans hclf
    have hE : polyHardy p (fun w => D n w - MvPolynomial.eval w (Q n)) ≤ 1 := by
      simpa using (polyHardy_const_le hp (by norm_num : (0 : ℝ) ≤ 1) fun w hw =>
        (hQ n w (fun j => (hw j).le)).trans (by
          dsimp [ε]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])))
    have h := polyHardy_sub_le hp (g := fun w => D n w - MvPolynomial.eval w (Q n)) hc
    simp only [sub_sub_cancel] at h
    exact h.trans (mul_le_mul' le_rfl (by simpa only [one_add_one_eq_two] using add_le_add hD hE))
  · have hD : Tendsto (D · w) atTop (𝓝 (f w)) :=
      ((hf.continuousOn w hw).continuousAt ((isOpen_polydisc d).mem_nhds hw)).tendsto.comp
        (polydisc_radial_dilation_tendsto w)
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv : Tendsto (fun n => D n w - MvPolynomial.eval w (Q n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
        (fun _ => norm_nonneg _) fun n => hQ n w (fun j => (hw j).le)
    simpa only [sub_zero, sub_sub_cancel] using hD.sub hconv

end

end PolydiscLean
