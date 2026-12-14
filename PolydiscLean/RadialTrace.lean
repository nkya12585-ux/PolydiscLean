import PolydiscLean.BoundaryPullback
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
open MeasureTheory Set Filter AddCircle
open scoped NNReal
open scoped ENNReal Topology
namespace PolydiscLean

noncomputable def radialTaylorCoeff (f : ℂ → ℂ) (r : Radius) (k : ℤ) : ℂ :=
  if 0 ≤ k then (k.toNat.factorial : ℂ)⁻¹ * (r.val : ℂ) ^ k.toNat *
    iteratedDeriv k.toNat f 0 else 0


theorem radial_fourierCoeff {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (r : Radius) :
    fourierCoeff (fun t : Circle1 => f ((r.val : ℂ) * boundaryPoint t)) =
      radialTaylorCoeff f r := by
  apply fourierCoeff_eq_of_hasSum
  intro t
  refine ((Nat.cast_injective (R := ℤ)).hasSum_iff (f := fun k =>
    fourier k t • radialTaylorCoeff f r k) ?_).mp ?_
  · intro k hk
    have hn : ¬ 0 ≤ k := fun h => hk ⟨k.toNat, Int.toNat_of_nonneg h⟩
    simp [radialTaylorCoeff, hn]
  · let z := (r.val : ℂ) * boundaryPoint t
    have hz : ‖z‖ = r.val := by
      simp [z, show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1]
    obtain ⟨R, hrR, hR⟩ := exists_between r.property.2
    let R' : NNReal := ⟨R, (r.property.1.trans hrR).le⟩
    have hd : DifferentiableOn ℂ f (Metric.closedBall 0 (R' : ℝ)) := by
      apply hf.mono
      intro w hw
      have hw' := Metric.mem_closedBall.mp hw
      rw [dist_zero_right] at hw'
      exact hw'.trans_lt hR
    have hR' : 0 < R' := r.property.1.trans hrR
    have hmem : z ∈ Metric.eball (0 : ℂ) (R' : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      rw [Metric.mem_ball, dist_zero_right, hz]
      exact hrR
    have hs := (hd.hasFPowerSeriesOnBall hR').hasSum_iteratedFDeriv hmem

    refine (show HasSum _ (f z) from by simpa only [zero_add] using hs).congr_fun fun n => ?_
    have hc (k : ℕ) : fourier (k : ℤ) t = boundaryPoint t ^ k := by
      induction k with
      | zero => simp
      | succ k hk => rw [Nat.cast_succ, fourier_add, hk, pow_succ]; rfl
    simp only [Function.comp_apply, hc, radialTaylorCoeff, Int.natCast_nonneg, ite_eq_left,
      Int.toNat_natCast, smul_eq_mul]
    have hm := ((iteratedFDeriv ℂ n f 0).map_smul_univ (fun _ => z) (fun _ => 1))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← iteratedDeriv_eq_iteratedFDeriv] at hm
    rw [hm]
    dsimp [z]
    rw [mul_pow]
    ring

noncomputable def radialCircleMap (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f unitDisc) (r : Radius) : C(Circle1, ℂ) :=
  ⟨fun t => f ((r.val : ℂ) * boundaryPoint t), by
    apply hf.continuousOn.comp_continuous
    · exact continuous_const.mul (fourier (T := (1:ℝ)) 1).continuous
    · intro t
      change ‖(r.val : ℂ) * boundaryPoint t‖ < 1
      simpa [show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos r.property.1] using r.property.2⟩

theorem radial_sum_sq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) (r : Radius) :
    HasSum (fun k => ‖radialTaylorCoeff f r k‖ ^ 2)
      (∫ t, ‖f ((r.val : ℂ) * boundaryPoint t)‖ ^ 2 ∂haar1) := by
  let F := radialCircleMap f hf r
  let H := ContinuousMap.toLp (E := ℂ) 2 haar1 ℂ F
  have h := hasSum_sq_fourierCoeff (T := 1) H
  have hcoeff (k : ℤ) : fourierCoeff H k = radialTaylorCoeff f r k := by
    rw [fourierCoeff_toLp]
    exact congrFun (radial_fourierCoeff hf r) k
  simp only [hcoeff] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toAEEqFun haar1 F] with t ht
  change ‖F t‖ ^ 2 = ‖H t‖ ^ 2
  exact congrArg (fun v : ℂ => ‖v‖ ^ 2) ht.symm


theorem radial_difference_sq_le {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc)
    {r R : Radius} (hrR : r ≤ R) :
    (∫ t, ‖f ((R.val : ℂ) * boundaryPoint t) -
      f ((r.val : ℂ) * boundaryPoint t)‖ ^ 2 ∂haar1) ≤
      (∫ t, ‖f ((R.val : ℂ) * boundaryPoint t)‖ ^ 2 ∂haar1) -
      (∫ t, ‖f ((r.val : ℂ) * boundaryPoint t)‖ ^ 2 ∂haar1) := by
  let F := radialCircleMap f hf R - radialCircleMap f hf r
  let H := ContinuousMap.toLp (E := ℂ) 2 haar1 ℂ F
  have hcoeff (k : ℤ) : fourierCoeff H k =
      radialTaylorCoeff f R k - radialTaylorCoeff f r k := by
    rw [fourierCoeff_toLp]
    have hi (s : Radius) : fourierCoeff (radialCircleMap f hf s) k =
        radialTaylorCoeff f s k := congrFun (radial_fourierCoeff hf s) k
    rw [← hi R, ← hi r]
    have hint (s : Radius) : Integrable (fun t : Circle1 =>
        fourier (-k) t • radialCircleMap f hf s t) haar1 :=
      Continuous.integrable_of_hasCompactSupport
        ((fourier (-k)).continuous.smul (radialCircleMap f hf s).continuous)
        (HasCompactSupport.of_compactSpace _)
    simpa only [fourierCoeff, ContinuousMap.sub_apply, smul_sub, F] using
      integral_sub (hint R) (hint r)
  have h := hasSum_sq_fourierCoeff (T := 1) H
  simp only [hcoeff] at h
  have he : (∫ t, ‖F t‖ ^ 2 ∂haar1) = ∫ t, ‖H t‖ ^ 2 ∂haar1 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun haar1 F] with t ht
    exact congrArg (fun v : ℂ => ‖v‖ ^ 2) ht.symm
  change (∫ t, ‖F t‖ ^ 2 ∂haar1) ≤ _
  rw [he]
  rw [← h.tsum_eq, ← ((radial_sum_sq hf R).sub (radial_sum_sq hf r)).tsum_eq]
  exact h.summable.tsum_le_tsum (fun k => by
    by_cases hk : 0 ≤ k
    · let c : ℂ := (k.toNat.factorial : ℂ)⁻¹ * iteratedDeriv k.toNat f 0
      have hc (s : Radius) : radialTaylorCoeff f s k = c * ((s.val ^ k.toNat : ℝ) : ℂ) := by
        simp [radialTaylorCoeff, hk, c]
        ring
      rw [hc R, hc r, ← mul_sub, ← Complex.ofReal_sub]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have ha : 0 ≤ r.val ^ k.toNat := pow_nonneg r.property.1.le _
      have hb : r.val ^ k.toNat ≤ R.val ^ k.toNat := pow_le_pow_left₀ r.property.1.le hrR _
      rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hb), abs_of_nonneg (sub_nonneg.mpr hb)]
      have hineq : (R.val ^ k.toNat - r.val ^ k.toNat) ^ 2 ≤
          (R.val ^ k.toNat) ^ 2 - (r.val ^ k.toNat) ^ 2 := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]
      simp only [mul_pow, ← mul_sub]
      exact mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
    · simp [radialTaylorCoeff, hk]) ((radial_sum_sq hf R).sub (radial_sum_sq hf r)).summable


theorem radial_rotation_integral {m : ℕ} (F : Torus m → ℝ) (hF : Continuous F) :
    (∫ u, ∫ t : Circle1, F ((fun _ => t) + u) ∂haar1 ∂torusMeasure m) =
      ∫ u, F u ∂torusMeasure m := by
  have hc : Continuous (Function.uncurry fun (u : Torus m) (t : Circle1) =>
      F ((fun _ => t) + u)) :=
    hF.comp ((continuous_pi fun _ => continuous_snd).add continuous_fst)
  rw [integral_integral_swap_of_hasCompactSupport hc (HasCompactSupport.of_compactSpace _)]
  have hi (t : Circle1) : (∫ u : Torus m, F ((fun _ => t) + u) ∂torusMeasure m) =
      ∫ u, F u ∂torusMeasure m := by
    unfold torusMeasure
    exact (measurePreserving_add_left _ (fun _ => t)).integral_comp
      (measurableEmbedding_addLeft _) F
  simp_rw [hi]
  simp

theorem radial_torus_diff_sq_le {m : ℕ} {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) {r R : Radius} (hrR : r ≤ R) :
    (∫ u, ‖G (ray u R.val) - G (ray u r.val)‖ ^ 2 ∂torusMeasure m) ≤
      (∫ u, ‖G (ray u R.val)‖ ^ 2 ∂torusMeasure m) -
      (∫ u, ‖G (ray u r.val)‖ ^ 2 ∂torusMeasure m) := by
  let A := fun (s : Radius) (u : Torus m) => G (ray u s.val)
  have hc (s : Radius) : Continuous (A s) := by
    apply hg.continuousOn.comp_continuous _ (fun u => ray_radius_mem u s)
    exact continuous_pi fun j => continuous_const.mul
      ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
  let F := fun s u => ‖A s u‖ ^ 2
  let D := fun u => ‖A R u - A r u‖ ^ 2
  change (∫ u, D u ∂torusMeasure m) ≤
    (∫ u, F R u ∂torusMeasure m) - (∫ u, F r u ∂torusMeasure m)
  rw [← radial_rotation_integral D (((hc R).sub (hc r)).norm.pow 2),
    ← radial_rotation_integral (F R) ((hc R).norm.pow 2),
    ← radial_rotation_integral (F r) ((hc r).norm.pow 2)]
  have hint (s : Radius) : Integrable (fun u : Torus m =>
      ∫ t : Circle1, F s ((fun _ => t) + u) ∂haar1) (torusMeasure m) := by
    have hp : Continuous (Function.uncurry fun (u : Torus m) (t : Circle1) =>
        F s ((fun _ => t) + u)) :=
      ((hc s).norm.pow 2).comp ((continuous_pi fun _ => continuous_snd).add continuous_fst)
    exact (hp.integrable_of_hasCompactSupport (μ := (torusMeasure m).prod haar1)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
  rw [← integral_sub (hint R) (hint r)]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun u => integral_nonneg fun _ => sq_nonneg _
  · exact (hint R).sub (hint r)
  · exact ae_of_all _ fun u => by
      simpa [D, F, A, slice, ray_rotate] using (radial_difference_sq_le (slice_diff hg u) hrR)


theorem radial_scalar_tendstoInMeasure {m : ℕ} {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) {C : ℝ}
    (hb : ∀ z ∈ polydisc m, ‖G z‖ ≤ C) :
    ∃ g : Torus m → ℂ, TendstoInMeasure (torusMeasure m)
      (fun n u => G (ray u (radii n).val)) atTop g := by
  let A := fun n (u : Torus m) => G (ray u (radii n).val)
  let E := fun n => ∫ u, ‖A n u‖ ^ 2 ∂torusMeasure m
  have hc (n : ℕ) : Continuous (A n) := by
    apply hg.continuousOn.comp_continuous _ (fun u => ray_radius_mem u _)
    exact continuous_pi fun j => continuous_const.mul
      ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
  have hm (n : ℕ) : MemLp (A n) 2 (torusMeasure m) :=
    MemLp.of_bound (hc n).aestronglyMeasurable C
      (ae_of_all _ fun u => hb _ (ray_radius_mem u _))
  let L := fun n => (hm n).toLp (A n)
  have hi (n k : ℕ) : Integrable (fun u => ‖A n u - A k u‖ ^ 2) (torusMeasure m) :=
    (((hc n).sub (hc k)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd (n k : ℕ) : dist (L n) (L k) ^ 2 =
      ∫ u, ‖A n u - A k u‖ ^ 2 ∂torusMeasure m := by
    rw [Lp.dist_edist, Lp.edist_toLp_toLp, eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by simp : (2 : ℝ≥0∞) ≠ ∞) ((hm n).sub (hm k)).aestronglyMeasurable]
    unfold eLpNorm'
    norm_num
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n k) (ae_of_all _ fun _ => sq_nonneg _),
      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hdle {n k : ℕ} (hnk : n ≤ k) : dist (L k) (L n) ^ 2 ≤ E k - E n := by
    rw [hd]
    exact radial_torus_diff_sq_le hg (radii_mono hnk)
  have he : Monotone E := fun n k hnk => sub_nonneg.mp ((sq_nonneg _).trans (hdle hnk))
  have heb : BddAbove (Set.range E) := by
    refine ⟨C ^ 2, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa [E] using (integral_mono_of_nonneg (μ := torusMeasure m)
      (f := fun u => ‖A n u‖ ^ 2) (g := fun _ => C ^ 2)
      (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
      (ae_of_all _ fun u => pow_le_pow_left₀ (norm_nonneg _) (hb _ (ray_radius_mem u _)) 2))
  have hlim := tendsto_atTop_ciSup he heb
  have hca : CauchySeq L := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1
      ((⨆ n, E n) - ε ^ 2) (by linarith [sq_pos_of_pos hε]))
    refine ⟨N, fun n hn k hk => ?_⟩
    wlog hnk : n ≤ k generalizing n k
    · rw [dist_comm]
      exact this k hk n hn (le_of_not_ge hnk)
    have hsmall := hN n hn
    have hupper := le_ciSup heb k
    have hd' := hdle hnk
    rw [dist_comm] at hd'
    nlinarith [show 0 ≤ dist (L n) (L k) from dist_nonneg]
  obtain ⟨g, hg'⟩ := cauchySeq_tendsto_of_complete hca
  have hmeasure := tendstoInMeasure_of_tendsto_Lp hg'

  exact ⟨g, TendstoInMeasure.congr_left (fun n => (hm n).coeFn_toLp) hmeasure⟩

set_option maxHeartbeats 1000000 in
theorem polydisc_radial_ae_subsequence {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d)) :
    ∃ (σ : ℕ → ℕ) (W : Torus m → (Fin d → ℂ)), StrictMono σ ∧
      ∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)) := by
  classical
  let V := fun n (u : Torus m) => Φ (ray u (radii n).val)
  have hg (j : Fin d) : ∃ g : Torus m → ℂ,
      TendstoInMeasure (torusMeasure m) (fun n u => V n u j) atTop g :=
    by
      have hj : Differentiable ℂ (fun w : Fin d → ℂ => w j) := differentiable_apply j
      have hc : DifferentiableOn ℂ (fun z : Fin m → ℂ => Φ z j) (polydisc m) :=
        hj.comp_differentiableOn hd
      have hb (z : Fin m → ℂ) (hz : z ∈ polydisc m) : ‖Φ z j‖ ≤ (1 : ℝ) :=
        (hΦ hz j).le
      exact radial_scalar_tendstoInMeasure (m := m) (G := fun z => Φ z j) hc hb
  choose g h using hg
  let W := fun (u : Torus m) j => g j u
  have hW : TendstoInMeasure (torusMeasure m) V atTop W := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hs (j : Fin d) := tendstoInMeasure_iff_norm.mp (h j) ε hε
    have hsum : Tendsto (fun n => ∑ j : Fin d, (torusMeasure m)
        {u | ε ≤ ‖V n u j - g j u‖}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => hs j)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    intro n
    calc
      _ ≤ (torusMeasure m) (⋃ j : Fin d, {u | ε ≤ ‖V n u j - g j u‖}) := by
        apply measure_mono
        intro u hu
        simp only [mem_iUnion, mem_ofPred_eq]
        by_contra! hh
        exact (not_lt_of_ge hu) ((pi_norm_lt_iff hε).mpr hh)
      _ ≤ _ := by
        have hm := measure_iUnion_le (μ := torusMeasure m)
          (fun j : Fin d => {u | ε ≤ ‖V n u j - g j u‖})
        rwa [tsum_fintype] at hm
  obtain ⟨σ, hσ, ht⟩ := hW.exists_seq_tendsto_ae
  exact ⟨σ, W, hσ, ht⟩

theorem holomorphic_pushforward_exists {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d)) :
    ∃ (σ : ℕ → ℕ) (W : Torus m → (Fin d → ℂ)), StrictMono σ ∧
      (∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) ∧
      IsProbabilityMeasure ((torusMeasure m).map W) ∧
      (∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) ∧
      ∀ p : ℝ, 0 < p → ∀ f : (Fin d → ℂ) → ℂ, Continuous f →
        DifferentiableOn ℂ f (polydisc d) →
        polyHardy p (f ∘ Φ) = ∫⁻ w, ‖f w‖ₑ ^ p ∂(torusMeasure m).map W := by
  obtain ⟨σ, W, hσ, ht⟩ := polydisc_radial_ae_subsequence hd hΦ
  exact ⟨σ, W, hσ, ht, pushforward_for_holomorphic_tests hd hΦ hσ.tendsto_atTop ht⟩


theorem differentiable_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun w : Fin d → ℂ => MvPolynomial.eval w P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using differentiable_const (c := c)
  | add P Q hP hQ => simpa only [MvPolynomial.eval_add] using hP.fun_add hQ
  | mul_X P j hP =>
      have hj : Differentiable ℂ (fun w : Fin d → ℂ => w j) := differentiable_apply j
      simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hP.fun_mul hj

set_option maxHeartbeats 1000000 in
theorem polynomial_pushforward_exists {m d : ℕ}
    {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d)) :
    ∃ (σ : ℕ → ℕ) (W : Torus m → (Fin d → ℂ)), StrictMono σ ∧
      (∀ᵐ u ∂torusMeasure m,
        Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) ∧
      IsProbabilityMeasure ((torusMeasure m).map W) ∧
      (∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) ∧
      ∀ p : ℝ, 0 < p → ∀ P : MvPolynomial (Fin d) ℂ,
        polyHardy p (fun z => MvPolynomial.eval (Φ z) P) =
          ∫⁻ w, ‖MvPolynomial.eval w P‖ₑ ^ p ∂(torusMeasure m).map W := by
  obtain ⟨σ, W, hσ, ht, hprob, hs, hpush⟩ := holomorphic_pushforward_exists hd hΦ
  refine ⟨σ, W, hσ, ht, hprob, hs, fun p hp P => ?_⟩
  have hP := differentiable_mvPolynomial_eval P
  exact hpush p hp (fun w : Fin d → ℂ => MvPolynomial.eval w P) hP.continuous hP.differentiableOn

end PolydiscLean

