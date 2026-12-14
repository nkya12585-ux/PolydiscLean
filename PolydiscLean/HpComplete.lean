import PolydiscLean.TheoremAllNecessity
import PolydiscLean.BallSubmean
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

open MeasureTheory Metric Set Filter Complex Finset
open scoped ENNReal Topology BoundedContinuousFunction

namespace PolydiscLean

noncomputable section

/-- Completeness of the Hardy space `H^p(𝔻^m)` for all `0 < p < ∞`: every Cauchy
sequence of holomorphic functions on `polydisc m` with finite `H^p` quasi-norms
converges in `polyHardy p` to a holomorphic function on `polydisc m` of finite `H^p`
quasi-norm. -/
theorem polyHardy_complete {m : ℕ} {p : ℝ} (hp : 0 < p)
    (f : ℕ → (Fin m → ℂ) → ℂ)
    (hd : ∀ n, DifferentiableOn ℂ (f n) (polydisc m))
    (hfin : ∀ n, polyHardy p (f n) ≠ ∞)
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ a b, N ≤ a → N ≤ b →
      polyHardy p (fun z => f a z - f b z) ≤ ε) :
    ∃ g : (Fin m → ℂ) → ℂ,
      DifferentiableOn ℂ g (polydisc m) ∧
      polyHardy p g ≠ ∞ ∧
      Tendsto (fun n => polyHardy p (fun z => f n z - g z)) atTop (𝓝 0) := by
  classical
  have hpoly_open : IsOpen (polydisc m) := by
    have heq : polydisc m = ⋂ j : Fin m, {z : Fin m → ℂ | ‖z j‖ < 1} := by
      ext z; simp [polydisc]
    rw [heq]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
  have hcauchy_pt : ∀ z ∈ polydisc m, CauchySeq (fun n => f n z) := by
    intro z hz
    let ρ : ℝ := if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => ‖z j‖) else 0
    have hρ0 : 0 ≤ ρ := by
      by_cases hm : 0 < m
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]
        exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ ⟨0, hm⟩))
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte, le_rfl]
    have hρ1 : ρ < 1 := by
      by_cases hm : 0 < m
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]
        exact (Finset.sup'_lt_iff ⟨⟨0, hm⟩, Finset.mem_univ _⟩).mpr fun j _ => hz j
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]; norm_num
    have hzρ : ∀ j, ‖z j‖ ≤ ρ := by
      intro j
      have hm : 0 < m := j.pos
      dsimp only [ρ]; simp only [hm, ↓reduceDIte]
      exact Finset.le_sup' (fun k => ‖z k‖) (Finset.mem_univ j)
    let Cρ : ℝ≥0∞ := ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * m))
    have hCρ_pos : 0 < Cρ := ENNReal.ofReal_pos.mpr (by positivity)
    have hCρ_ne : Cρ ≠ ∞ := ENNReal.ofReal_ne_top
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    let ε0 : ℝ≥0∞ := ENNReal.ofReal δ ^ p / Cρ
    have hε0 : 0 < ε0 :=
      ENNReal.div_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hδ) ENNReal.ofReal_ne_top).ne' hCρ_ne
    let ε : ℝ≥0∞ := min ε0 1
    have hε : 0 < ε := lt_min hε0 zero_lt_one
    have hε_ne : ε ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (ENNReal.half_pos hε.ne')
    refine ⟨N, fun a ha b hb => ?_⟩
    have hdiff : DifferentiableOn ℂ (fun w => f a w - f b w) (polydisc m) := (hd a).sub (hd b)
    have hpt := polydisc_point_eval hp hρ0 hρ1 hdiff hzρ
    have hbd : ‖f a z - f b z‖ₑ ^ p < ENNReal.ofReal δ ^ p := by
      calc ‖f a z - f b z‖ₑ ^ p
        ≤ Cρ * polyHardy p (fun w => f a w - f b w) := hpt
        _ ≤ Cρ * (ε / 2) := mul_le_mul_of_nonneg_left (hN a b ha hb) zero_le
        _ < Cρ * ε := ENNReal.mul_lt_mul_right hCρ_pos.ne' hCρ_ne (ENNReal.half_lt_self hε.ne' hε_ne)
        _ ≤ Cρ * ε0 := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
        _ = ENNReal.ofReal δ ^ p := ENNReal.mul_div_cancel hCρ_pos.ne' hCρ_ne
    rw [dist_eq_norm, ← ENNReal.ofReal_lt_ofReal_iff hδ, ofReal_norm]
    exact (ENNReal.rpow_lt_rpow_iff hp).mp hbd
  let G : (Fin m → ℂ) → ℂ := fun z =>
    if hz : z ∈ polydisc m then (cauchySeq_tendsto_of_complete (hcauchy_pt z hz)).choose else 0
  have hG_lim : ∀ z ∈ polydisc m, Tendsto (fun n => f n z) atTop (𝓝 (G z)) := by
    intro z hz
    dsimp only [G]
    simp only [hz, ↓reduceDIte]
    exact (cauchySeq_tendsto_of_complete (hcauchy_pt z hz)).choose_spec
  have hG_unif : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      TendstoUniformlyOn f G atTop {z : Fin m → ℂ | ∀ j, ‖z j‖ ≤ ρ} := by
    intro ρ hρ0 hρ1
    let Cρ : ℝ≥0∞ := ENNReal.ofReal (((3 + ρ) / (1 - ρ)) ^ (2 * m))
    have hCρ_pos : 0 < Cρ := ENNReal.ofReal_pos.mpr (by positivity)
    have hCρ_ne : Cρ ≠ ∞ := ENNReal.ofReal_ne_top
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    let ε0 : ℝ≥0∞ := ENNReal.ofReal (δ / 2) ^ p / Cρ
    have hε0 : 0 < ε0 :=
      ENNReal.div_pos (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos hδ)) ENNReal.ofReal_ne_top).ne' hCρ_ne
    let ε : ℝ≥0∞ := min ε0 1
    have hε : 0 < ε := lt_min hε0 zero_lt_one
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (ENNReal.half_pos hε.ne')
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz => ?_⟩
    have hz_poly : z ∈ polydisc m := fun j => (hz j).trans_lt hρ1
    have hfa : ∀ a, N ≤ a → ‖f a z - f n z‖ ≤ δ / 2 := by
      intro a ha
      have hdiff : DifferentiableOn ℂ (fun w => f a w - f n w) (polydisc m) := (hd a).sub (hd n)
      have hpt := polydisc_point_eval hp hρ0 hρ1 hdiff hz
      have hbd : ‖f a z - f n z‖ₑ ^ p ≤ ENNReal.ofReal (δ / 2) ^ p := by
        calc ‖f a z - f n z‖ₑ ^ p
          ≤ Cρ * polyHardy p (fun w => f a w - f n w) := hpt
          _ ≤ Cρ * (ε / 2) := mul_le_mul_of_nonneg_left (hN a n ha hn) zero_le
          _ ≤ Cρ * ε0 := mul_le_mul_of_nonneg_left (ENNReal.half_le_self.trans (min_le_left _ _)) zero_le
          _ = ENNReal.ofReal (δ / 2) ^ p := ENNReal.mul_div_cancel hCρ_pos.ne' hCρ_ne
      rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le, ofReal_norm]
      exact (ENNReal.rpow_le_rpow_iff hp).mp hbd
    have hdist : dist (G z) (f n z) ≤ δ / 2 := by
      refine le_of_tendsto (Tendsto.dist (hG_lim z hz_poly) tendsto_const_nhds) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with a ha
      rw [dist_eq_norm]
      exact hfa a ha
    exact hdist.trans_lt (half_lt_self hδ)
  have hG_diff : DifferentiableOn ℂ G (polydisc m) := by
    intro z hz
    let ρ : ℝ := if hm : 0 < m then Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j => ‖z j‖) else 0
    have hρ0 : 0 ≤ ρ := by
      by_cases hm : 0 < m
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]
        exact le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ ⟨0, hm⟩))
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte, le_rfl]
    have hρ1 : ρ < 1 := by
      by_cases hm : 0 < m
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]
        exact (Finset.sup'_lt_iff ⟨⟨0, hm⟩, Finset.mem_univ _⟩).mpr fun j _ => hz j
      · dsimp only [ρ]; simp only [hm, ↓reduceDIte]; norm_num
    let ρ' : ℝ := (1 + ρ) / 2
    have hρ'0 : 0 ≤ ρ' := by unfold ρ'; linarith
    have hρ'1 : ρ' < 1 := by unfold ρ'; linarith
    have hz_open : z ∈ {w : Fin m → ℂ | ∀ j, ‖w j‖ < ρ'} := by
      intro j
      have hm : 0 < m := j.pos
      have hle : ‖z j‖ ≤ ρ := by
        dsimp only [ρ]; simp only [hm, ↓reduceDIte]
        exact Finset.le_sup' (fun k => ‖z k‖) (Finset.mem_univ j)
      unfold ρ'; linarith
    let ρ'' : ℝ := (2 + ρ) / 3
    have hρ'ρ'' : ρ' < ρ'' := by unfold ρ' ρ''; linarith
    have hρ''0 : 0 ≤ ρ'' := by unfold ρ''; linarith
    have hρ''1 : ρ'' < 1 := by unfold ρ''; linarith
    let r_c : ℝ := (ρ'' - ρ') / 2
    have hrc : 0 < r_c := by unfold r_c; linarith
    have hop : IsOpen {w : Fin m → ℂ | ∀ j, ‖w j‖ < ρ'} := by
      have heq : {w : Fin m → ℂ | ∀ j, ‖w j‖ < ρ'} = ⋂ j : Fin m, {w : Fin m → ℂ | ‖w j‖ < ρ'} := by
        ext w; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
    have hsub : {w : Fin m → ℂ | ∀ j, ‖w j‖ < ρ'} ⊆ {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ'} := fun _ hw j => (hw j).le
    have hsub_poly : {w : Fin m → ℂ | ∀ j, ‖w j‖ < ρ'} ⊆ polydisc m := fun _ hw j => (hw j).trans hρ'1
    have hf'_cauchy : UniformCauchySeqOn (fun n => fderiv ℂ (f n)) atTop {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ'} := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      let δ : ℝ := ε * r_c / ((m : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let S'' := {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ''}
      have hunif'' : UniformCauchySeqOn f atTop S'' := (hG_unif ρ'' hρ''0 hρ''1).uniformCauchySeqOn
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hunif'' (δ / 2) (half_pos hδ)
      refine ⟨N, fun a ha b hb x hx => ?_⟩
      rw [dist_eq_norm]
      have hx_poly : x ∈ polydisc m := fun j => lt_of_le_of_lt (hx j) (hρ'ρ''.trans hρ''1)
      have hfa_diff : DifferentiableAt ℂ (f a) x := (hd a x hx_poly).differentiableAt (hpoly_open.mem_nhds hx_poly)
      have hfb_diff : DifferentiableAt ℂ (f b) x := (hd b x hx_poly).differentiableAt (hpoly_open.mem_nhds hx_poly)
      have hsub_fderiv : fderiv ℂ (f a) x - fderiv ℂ (f b) x = fderiv ℂ (fun w => f a w - f b w) x :=
        (fderiv_sub hfa_diff hfb_diff).symm
      rw [hsub_fderiv]
      have hbound : ‖fderiv ℂ (fun w => f a w - f b w) x‖ ≤ (m : ℝ) * ((δ / 2) / r_c) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
        have hv_eq : v = ∑ k : Fin m, v k • (Pi.single k 1 : Fin m → ℂ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hderiv_k : ∀ k : Fin m,
            ‖(fderiv ℂ (fun w => f a w - f b w) x) (Pi.single k 1)‖ ≤ (δ / 2) / r_c := by
          intro k
          let e_k : Fin m → ℂ := Pi.single k 1
          let φ_k : ℂ → ℂ := fun u => f a (x + u • e_k) - f b (x + u • e_k)
          have hek_bd : ∀ j : Fin m, ‖e_k j‖ ≤ 1 := fun j => by
            dsimp only [e_k]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [Pi.single_eq_of_ne hjk]
          have hsub_ball : ∀ u ∈ ball (0 : ℂ) (2 * r_c), x + u • e_k ∈ polydisc m := by
            intro u hu j
            have hu_lt : ‖u‖ < 2 * r_c := by simpa [mem_ball_zero_iff] using hu
            have hnorm_j : ‖(x + u • e_k) j‖ ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖ := by
              change ‖x j + u * e_k j‖ ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖
              simpa [norm_mul] using norm_add_le (x j) (u * e_k j)
            calc ‖(x + u • e_k) j‖
              ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖ := hnorm_j
              _ ≤ ρ' + ‖u‖ * 1 := add_le_add (hx j) (mul_le_mul_of_nonneg_left (hek_bd j) (norm_nonneg _))
              _ < ρ' + 2 * r_c := by linarith
              _ = ρ'' := by unfold r_c; ring
              _ < 1 := hρ''1
          have hφ_diff : DifferentiableOn ℂ φ_k (ball (0 : ℂ) (2 * r_c)) := by
            refine ((hd a).sub (hd b)).comp ?_ hsub_ball
            exact (differentiable_pi.mpr fun j =>
              (differentiable_const (x j)).add (differentiable_id.mul_const (e_k j))).differentiableOn
          have hφ_cl : DiffContOnCl ℂ φ_k (ball (0 : ℂ) r_c) :=
            ⟨hφ_diff.mono (ball_subset_ball (by linarith)),
              (hφ_diff.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))))⟩
          have hsphere : ∀ u ∈ sphere (0 : ℂ) r_c, ‖φ_k u‖ ≤ δ / 2 := by
            intro u hu
            have hu_mem : x + u • e_k ∈ S'' := by
              intro j
              have hu_eq : ‖u‖ = r_c := by simpa [mem_sphere_iff_norm] using hu
              have hnorm_j : ‖(x + u • e_k) j‖ ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖ := by
                change ‖x j + u * e_k j‖ ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖
                simpa [norm_mul] using norm_add_le (x j) (u * e_k j)
              calc ‖(x + u • e_k) j‖
                ≤ ‖x j‖ + ‖u‖ * ‖e_k j‖ := hnorm_j
                _ ≤ ρ' + ‖u‖ * 1 := add_le_add (hx j) (mul_le_mul_of_nonneg_left (hek_bd j) (norm_nonneg _))
                _ ≤ ρ' + 2 * r_c := by rw [hu_eq]; linarith
                _ = ρ'' := by unfold r_c; ring
            simpa [φ_k, dist_eq_norm] using (hN a ha b hb _ hu_mem).le
          have hd0 : HasDerivAt φ_k ((fderiv ℂ (fun w => f a w - f b w) x) e_k) 0 := by
            have hf0 : HasFDerivAt (fun w => f a w - f b w) (fderiv ℂ (fun w => f a w - f b w) x) (x + (0 : ℂ) • e_k) := by
              rw [zero_smul, add_zero]
              exact (hfa_diff.sub hfb_diff).hasFDerivAt
            have hg0 : HasDerivAt (fun u : ℂ => x + u • e_k) e_k 0 := by
              refine hasDerivAt_pi.mpr fun j => ?_
              have h1 := (hasDerivAt_const (0 : ℂ) (x j)).add ((hasDerivAt_id (0 : ℂ)).mul_const (e_k j))
              change HasDerivAt (fun u => x j + u * e_k j) (0 + 1 * e_k j) 0 at h1
              rw [zero_add, one_mul] at h1
              exact h1
            exact hf0.comp_hasDerivAt 0 hg0
          rw [← hd0.deriv]
          exact norm_deriv_le_of_forall_mem_sphere_norm_le hrc hφ_cl hsphere
        calc ‖(fderiv ℂ (fun w => f a w - f b w) x) v‖
          = ‖(fderiv ℂ (fun w => f a w - f b w) x) (∑ k : Fin m, v k • (Pi.single k 1 : Fin m → ℂ))‖ := by
              conv_lhs => rw [hv_eq]
          _ = ‖∑ k : Fin m, v k • (fderiv ℂ (fun w => f a w - f b w) x) (Pi.single k 1)‖ := by
              simp only [map_sum, map_smul]
          _ ≤ ∑ k : Fin m, ‖v k • (fderiv ℂ (fun w => f a w - f b w) x) (Pi.single k 1)‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin m, ‖v‖ * ((δ / 2) / r_c) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul]
              exact mul_le_mul (norm_le_pi_norm v k) (hderiv_k k) (norm_nonneg _) (norm_nonneg _)
          _ = (m : ℝ) * ((δ / 2) / r_c) * ‖v‖ := by simp [mul_comm, mul_assoc]
      calc ‖fderiv ℂ (fun w => f a w - f b w) x‖
        ≤ (m : ℝ) * ((δ / 2) / r_c) := hbound
        _ < (m + 1 : ℝ) * (δ / r_c) := by
            have h1 : (m : ℝ) < (m : ℝ) + 1 := lt_add_one _
            have h2 : (δ / 2) / r_c < δ / r_c := div_lt_div_of_pos_right (half_lt_self hδ) hrc
            exact mul_lt_mul' h1.le h2 (by positivity) (by positivity)
        _ = ε := by unfold δ; field_simp [hrc.ne']
    let g' : (Fin m → ℂ) → ((Fin m → ℂ) →L[ℂ] ℂ) := fun x =>
      if hx : x ∈ {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ'} then
        (cauchySeq_tendsto_of_complete (hf'_cauchy.cauchySeq hx)).choose
      else 0
    have hg'_lim : ∀ x ∈ {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ'},
        Tendsto (fun n => fderiv ℂ (f n) x) atTop (𝓝 (g' x)) := by
      intro x hx
      dsimp only [g']; simp only [hx, ↓reduceDIte]
      exact (cauchySeq_tendsto_of_complete (hf'_cauchy.cauchySeq hx)).choose_spec
    have hg'_unif : TendstoUniformlyOn (fun n => fderiv ℂ (f n)) g' atTop {w : Fin m → ℂ | ∀ j, ‖w j‖ ≤ ρ'} := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hf'_cauchy (ε / 2) (half_pos hε)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
      have hdist : dist (g' x) (fderiv ℂ (f n) x) ≤ ε / 2 := by
        refine le_of_tendsto (Tendsto.dist (hg'_lim x hx) tendsto_const_nhds) ?_
        filter_upwards [Filter.eventually_ge_atTop N] with a ha
        exact (hN a ha n hn x hx).le
      exact hdist.trans_lt (half_lt_self hε)
    have hdiff_op : HasFDerivAt G (g' z) z :=
      hasFDerivAt_of_tendstoUniformlyOn hop (hg'_unif.mono hsub)
        (fun n w hw => ((hd n w (hsub_poly hw)).differentiableAt (hpoly_open.mem_nhds (hsub_poly hw))).hasFDerivAt)
        (fun w hw => hG_lim w (hsub_poly hw)) hz_open
    exact hdiff_op.differentiableAt.differentiableWithinAt
  have htail_bd : ∀ {n N : ℕ} {ε : ℝ≥0∞},
      (∀ k, N ≤ k → polyHardy p (fun z => f n z - f k z) ≤ ε) →
      polyHardy p (fun z => f n z - G z) ≤ ε := by
    intro n N ε hNk
    refine iSup_le fun r => ?_
    have hr0 : 0 ≤ r.val := r.property.1.le
    have hr1 : r.val < 1 := r.property.2
    have hray_norm : ∀ (u : Torus m) j, ‖ray u r.val j‖ ≤ r.val := fun u j => by
      have hb : ‖boundaryPoint (u j)‖ = 1 := Circle.norm_coe _
      change ‖(r.val : ℂ) * boundaryPoint (u j)‖ ≤ r.val
      rw [norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    have hray_poly : ∀ u : Torus m, ray u r.val ∈ polydisc m := fun u j => (hray_norm u j).trans_lt hr1
    have hmeas : ∀ k, Measurable (fun u : Torus m => ‖f n (ray u r.val) - f k (ray u r.val)‖ₑ ^ p) := by
      intro k
      have hc_ray : Continuous (fun u : Torus m => ray u r.val) :=
        continuous_pi fun j => continuous_const.mul ((fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply j))
      have hfn : Continuous (fun u : Torus m => f n (ray u r.val)) :=
        (hd n).continuousOn.comp_continuous hc_ray hray_poly
      have hfk : Continuous (fun u : Torus m => f k (ray u r.val)) :=
        (hd k).continuousOn.comp_continuous hc_ray hray_poly
      exact (hfn.sub hfk).measurable.eNorm.pow_const p
    have hpt_lim : ∀ u : Torus m, Tendsto (fun k => ‖f n (ray u r.val) - f k (ray u r.val)‖ₑ ^ p) atTop
        (𝓝 (‖f n (ray u r.val) - G (ray u r.val)‖ₑ ^ p)) := by
      intro u
      exact ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto).comp
        (tendsto_const_nhds.sub (hG_lim (ray u r.val) (hray_poly u))).eNorm
    have hle_lim : (∫⁻ u : Torus m, ‖f n (ray u r.val) - G (ray u r.val)‖ₑ ^ p ∂torusMeasure m) ≤
        Filter.liminf (fun k => ∫⁻ u : Torus m, ‖f n (ray u r.val) - f k (ray u r.val)‖ₑ ^ p ∂torusMeasure m) atTop := by
      calc (∫⁻ u : Torus m, ‖f n (ray u r.val) - G (ray u r.val)‖ₑ ^ p ∂torusMeasure m)
        = ∫⁻ u : Torus m, Filter.liminf (fun k => ‖f n (ray u r.val) - f k (ray u r.val)‖ₑ ^ p) atTop ∂torusMeasure m :=
            lintegral_congr fun u => ((hpt_lim u).liminf_eq).symm
        _ ≤ Filter.liminf (fun k => ∫⁻ u : Torus m, ‖f n (ray u r.val) - f k (ray u r.val)‖ₑ ^ p ∂torusMeasure m) atTop :=
            lintegral_liminf_le hmeas
    refine hle_lim.trans (Filter.liminf_le_of_frequently_le' ?_)
    exact (Filter.eventually_ge_atTop N |>.mono fun k hk =>
      (le_iSup (fun r' : Radius => ∫⁻ u : Torus m, ‖f n (ray u r'.val) - f k (ray u r'.val)‖ₑ ^ p ∂torusMeasure m) r).trans
        (hNk k hk)).frequently
  refine ⟨G, hG_diff, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hcauchy 1 zero_lt_one
    have hdiff_bd : polyHardy p (fun z => f N z - G z) ≤ 1 := htail_bd (fun k hk => hN N k le_rfl hk)
    have hsub_bd : polyHardy p (fun z => G z - f N z) ≤ 1 := by
      have hsame : polyHardy p (fun z => G z - f N z) = polyHardy p (fun z => f N z - G z) := by
        unfold polyHardy
        congr 1; ext r; congr 1; ext u; rw [eNorm_sub_rev]
      rw [hsame]; exact hdiff_bd
    rw [show G = fun z => (G z - f N z) + f N z from funext fun z => by ring]
    have hle := polyHardy_add hp (hG_diff.continuousOn.sub (hd N).continuousOn) (hd N).continuousOn
    refine (hle.trans_lt ?_).ne
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num))
      (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hsub_bd ENNReal.one_lt_top, (hfin N).lt_top⟩)
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun n hn => htail_bd (fun k hk => hN n k hn hk)⟩

/-- For any family of polynomials with uniformly bounded `H^p(𝔻^d)` quasi-norms and
any `0 ≤ ρ < 1`, the dilated polynomials `w ↦ Q n (ρ • w)` have a subsequence
converging uniformly on the closed polydisc `closedPolydisc d`. -/
theorem polyHardy_arzela_dilation {d : ℕ} {p ρ : ℝ} (hp : 0 < p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Q : ℕ → MvPolynomial (Fin d) ℂ)
    {B : ℝ≥0∞} (hB_ne : B ≠ ∞)
    (hB : ∀ n, polyHardy p (fun w => MvPolynomial.eval w (Q n)) ≤ B) :
    ∃ (φ : ℕ → ℕ) (g : (Fin d → ℂ) → ℂ),
      StrictMono φ ∧
      ContinuousOn g (closedPolydisc d) ∧
      TendstoUniformlyOn (fun n w => MvPolynomial.eval ((ρ : ℂ) • w) (Q (φ n))) g atTop (closedPolydisc d) := by
  classical
  let ρ' : ℝ := (1 + ρ) / 2
  have hρ'0 : 0 ≤ ρ' := by unfold ρ'; linarith
  have hρ'1 : ρ' < 1 := by unfold ρ'; linarith
  let r_c : ℝ := (1 - ρ) / 4
  have hrc : 0 < r_c := by unfold r_c; linarith
  have hρrc : ρ + r_c ≤ ρ' := by unfold ρ' r_c; linarith
  let Cρ' : ℝ≥0∞ := ENNReal.ofReal (((3 + ρ') / (1 - ρ')) ^ (2 * d))
  let M_e : ℝ≥0∞ := (Cρ' * B) ^ (1 / p)
  have hM_ne : M_e ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_ne)
  let M : ℝ := M_e.toReal + 1
  have hM0 : 0 ≤ M := by unfold M; positivity
  have hbd_ρ' : ∀ (n : ℕ) (w : Fin d → ℂ), (∀ j, ‖w j‖ ≤ ρ') →
      ‖MvPolynomial.eval w (Q n)‖ ≤ M := by
    intro n w hw
    have hpt := polydisc_point_eval hp hρ'0 hρ'1 (differentiable_mvPolynomial_eval (Q n)).differentiableOn hw
    have hpow : ‖MvPolynomial.eval w (Q n)‖ₑ ^ p ≤ Cρ' * B :=
      hpt.trans (mul_le_mul_of_nonneg_left (hB n) zero_le)
    have he : ‖MvPolynomial.eval w (Q n)‖ₑ ≤ M_e := by
      have h1 : (‖MvPolynomial.eval w (Q n)‖ₑ ^ p) ^ (1 / p) ≤ (Cρ' * B) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpow (by positivity)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h1
    rw [← ENNReal.ofReal_toReal hM_ne, ← ofReal_norm] at he
    have hr := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp he
    linarith [show M_e.toReal ≤ M by unfold M; linarith]
  let L_lip : ℝ := (d : ℝ) * (M / r_c)
  have hL0 : 0 ≤ L_lip := by positivity
  have h_lip : ∀ (n : ℕ) (z w : Fin d → ℂ), z ∈ closedPolydisc d → w ∈ closedPolydisc d →
      ‖MvPolynomial.eval ((ρ : ℂ) • z) (Q n) - MvPolynomial.eval ((ρ : ℂ) • w) (Q n)‖ ≤
        L_lip * dist z w := by
    intro n z w hz hw
    let step : ℕ → Fin d → ℂ := fun k j => if j.val < k then (ρ : ℂ) * z j else (ρ : ℂ) * w j
    have hstep_bd : ∀ (k : ℕ) (j : Fin d), ‖step k j‖ ≤ ρ := by
      intro k j
      dsimp only [step]
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        exact mul_le_of_le_one_right hρ0 (hz j)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        exact mul_le_of_le_one_right hρ0 (hw j)
    have hstep_d : step d = (ρ : ℂ) • z := by
      ext j; simp [step, j.isLt]
    have hstep_0 : step 0 = (ρ : ℂ) • w := by
      ext j; simp [step]
    have htel : MvPolynomial.eval ((ρ : ℂ) • z) (Q n) - MvPolynomial.eval ((ρ : ℂ) • w) (Q n) =
        ∑ k : Fin d, (MvPolynomial.eval (step (k.val + 1)) (Q n) - MvPolynomial.eval (step k.val) (Q n)) := by
      rw [← hstep_d, ← hstep_0, Fin.sum_univ_eq_sum_range (fun k => MvPolynomial.eval (step (k + 1)) (Q n) - MvPolynomial.eval (step k) (Q n)) d]
      exact (Finset.sum_range_sub (fun k => MvPolynomial.eval (step k) (Q n)) d).symm
    have hcoord_diff : ∀ k : Fin d,
        ‖MvPolynomial.eval (step (k.val + 1)) (Q n) - MvPolynomial.eval (step k.val) (Q n)‖ ≤
          (M / r_c) * dist z w := by
      intro k
      let f_k : ℂ → ℂ := fun u => MvPolynomial.eval (Function.update (step k.val) k u) (Q n)
      have hf_diff : Differentiable ℂ f_k := by
        refine (differentiable_mvPolynomial_eval (Q n)).comp (differentiable_pi.mpr fun j => ?_)
        by_cases hj : j = k
        · subst hj; simpa [Function.update_self] using differentiable_id
        · simpa [Function.update_of_ne hj] using differentiable_const _
      have hupd_step0 : Function.update (step k.val) k ((ρ : ℂ) * w k) = step k.val := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [step]
        · simp [hj]
      have hupd_step1 : Function.update (step k.val) k ((ρ : ℂ) * z k) = step (k.val + 1) := by
        ext j
        by_cases hj : j = k
        · subst hj; simp [step]
        · rw [Function.update_of_ne hj]
          dsimp only [step]
          have hne : j.val ≠ k.val := fun h => hj (Fin.ext h)
          simp only [Nat.lt_succ_iff, le_iff_lt_or_eq, hne, or_false]
      have hderiv_bd : ∀ ζ ∈ closedBall (0 : ℂ) ρ, ‖deriv f_k ζ‖ ≤ M / r_c := by
        intro ζ hζ
        have hsphere : ∀ u ∈ sphere ζ r_c, ‖f_k u‖ ≤ M := by
          intro u hu
          refine hbd_ρ' n (Function.update (step k.val) k u) fun j => ?_
          by_cases hj : j = k
          · subst hj; rw [Function.update_self]
            have hdist : ‖u - ζ‖ = r_c := by simpa [mem_sphere_iff_norm] using hu
            have hζn : ‖ζ‖ ≤ ρ := by simpa [mem_closedBall_zero_iff] using hζ
            calc ‖u‖ = ‖(u - ζ) + ζ‖ := by ring_nf
              _ ≤ ‖u - ζ‖ + ‖ζ‖ := norm_add_le _ _
              _ ≤ r_c + ρ := add_le_add hdist.le hζn
              _ ≤ ρ' := by linarith [hρrc]
          · rw [Function.update_of_ne hj]
            exact (hstep_bd k.val j).trans (by linarith [hρrc, hrc])
        exact norm_deriv_le_of_forall_mem_sphere_norm_le hrc hf_diff.diffContOnCl hsphere
      have ha_mem : (ρ : ℂ) * w k ∈ closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        exact mul_le_of_le_one_right hρ0 (hw k)
      have hb_mem : (ρ : ℂ) * z k ∈ closedBall (0 : ℂ) ρ := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        exact mul_le_of_le_one_right hρ0 (hz k)
      have hmvt := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hf_diff.differentiableAt) hderiv_bd ha_mem hb_mem
      have hle_dist : ‖(ρ : ℂ) * z k - (ρ : ℂ) * w k‖ ≤ dist z w := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
        exact (mul_le_of_le_one_left (norm_nonneg _) hρ1.le).trans
          ((norm_le_pi_norm (z - w) k).trans_eq (dist_eq_norm z w).symm)
      calc ‖MvPolynomial.eval (step (k.val + 1)) (Q n) - MvPolynomial.eval (step k.val) (Q n)‖
        = ‖f_k ((ρ : ℂ) * z k) - f_k ((ρ : ℂ) * w k)‖ := by dsimp only [f_k]; rw [hupd_step1, hupd_step0]
        _ ≤ (M / r_c) * ‖(ρ : ℂ) * z k - (ρ : ℂ) * w k‖ := hmvt
        _ ≤ (M / r_c) * dist z w := mul_le_mul_of_nonneg_left hle_dist (by positivity)
    rw [htel]
    calc ‖∑ k : Fin d, (MvPolynomial.eval (step (k.val + 1)) (Q n) - MvPolynomial.eval (step k.val) (Q n))‖
      ≤ ∑ k : Fin d, ‖MvPolynomial.eval (step (k.val + 1)) (Q n) - MvPolynomial.eval (step k.val) (Q n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : Fin d, (M / r_c) * dist z w := Finset.sum_le_sum fun k _ => hcoord_diff k
      _ = L_lip * dist z w := by simp [L_lip, mul_assoc]
  have hK_comp : IsCompact (closedPolydisc d) := by
    have heq : closedPolydisc d = Set.pi univ (fun _ : Fin d => closedBall (0 : ℂ) 1) := by
      ext w; simp [closedPolydisc]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have : CompactSpace (closedPolydisc d) := isCompact_iff_compactSpace.mp hK_comp
  let F : ℕ → (closedPolydisc d →ᵇ ℂ) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun w => MvPolynomial.eval ((ρ : ℂ) • w.val) (Q n),
        (differentiable_mvPolynomial_eval (Q n)).continuous.comp
          (continuous_pi fun k => continuous_const.mul ((continuous_apply k).comp continuous_subtype_val))⟩
  have hin_s : ∀ (f : closedPolydisc d →ᵇ ℂ) (x : closedPolydisc d), f ∈ Set.range F →
      f x ∈ closedBall (0 : ℂ) M := by
    intro f x ⟨n, hn⟩
    subst hn
    rw [mem_closedBall_zero_iff]
    refine hbd_ρ' n ((ρ : ℂ) • x.val) fun j => ?_
    change ‖(ρ : ℂ) * x.val j‖ ≤ ρ'
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
    exact (mul_le_of_le_one_right hρ0 (x.property j)).trans (by linarith [hρrc])
  have hequicont : Equicontinuous ((↑) : Set.range F → closedPolydisc d → ℂ) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r => L_lip * r) ?_ _ ?_
    · have hc : Continuous (fun r : ℝ => L_lip * r) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    · intro x y ⟨_, n, rfl⟩
      rw [dist_eq_norm]
      exact h_lip n x.val y.val x.property y.property
  have hcomp_closure : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) M) (isCompact_closedBall 0 M)
      (Set.range F) hin_s hequicont
  obtain ⟨g_bd, _, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_closure.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
  let g : (Fin d → ℂ) → ℂ := fun w => if hw : w ∈ closedPolydisc d then g_bd ⟨w, hw⟩ else 0
  have hg_cont : ContinuousOn g (closedPolydisc d) := by
    intro w hw
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.continuousAt_iff.mp (g_bd.continuous.continuousAt (x := ⟨w, hw⟩)) ε hε
    refine ⟨δ, hδ, fun x hx hxw => ?_⟩
    change dist (if hx' : x ∈ closedPolydisc d then g_bd ⟨x, hx'⟩ else 0)
      (if hw' : w ∈ closedPolydisc d then g_bd ⟨w, hw'⟩ else 0) < ε
    simp only [hx, hw, ↓reduceDIte]
    exact hmap hxw
  have h_unif : TendstoUniformlyOn (fun n w => MvPolynomial.eval ((ρ : ℂ) • w) (Q (φ n))) g atTop (closedPolydisc d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_lim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn w hw => ?_⟩
    have hdist : dist (g_bd ⟨w, hw⟩) (F (φ n) ⟨w, hw⟩) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist (x := (⟨w, hw⟩ : closedPolydisc d))).trans_lt
        (by rw [dist_comm]; exact hN n hn)
    simpa [g, hw, F] using hdist
  exact ⟨φ, g, hφ_mono, hg_cont, h_unif⟩

/-- Submean inequality (`eq:large`): on any ball `ball c (t / 8)` whose doubled ball
`ball c (t / 4)` stays inside the domain of holomorphy of `h`, the `p/2`-th power
of the `L²` integral on `ball c (t / 8)` is controlled by the `L^p` integral on
`ball c (t / 4)`. -/
theorem ball_l2_pow_le_ball_lp {p : ℝ} (hp : 0 < p) {c : ℂ} {t : ℝ} (ht : 0 < t)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball c (t / 4))) :
    (∫⁻ u in ball c (t / 8), ‖h u‖ₑ ^ 2 ∂areaMeasure) ^ (p / 2) ≤
      ENNReal.ofReal (((t / 8) ^ 2) ^ (p / 2) / (t / 16) ^ 2) *
        ∫⁻ w in ball c (t / 4), ‖h w‖ₑ ^ p ∂areaMeasure := by
  let I_p : ℝ≥0∞ := ∫⁻ w in ball c (t / 4), ‖h w‖ₑ ^ p ∂areaMeasure
  by_cases hI : I_p = ∞
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (((t / 8) ^ 2) ^ (p / 2) / (t / 16) ^ 2) :=
      ENNReal.ofReal_pos.mpr (div_pos (Real.rpow_pos_of_pos (sq_pos_of_pos (by positivity)) _)
        (sq_pos_of_pos (by positivity)))
    have hI_eq : ∫⁻ w in ball c (t / 4), ‖h w‖ₑ ^ p ∂areaMeasure = ∞ := hI
    rw [hI_eq, ENNReal.mul_top hpos.ne']
    exact le_top
  · let K₁ : ℝ≥0∞ := ENNReal.ofReal ((t / 16) ^ 2)
    have hK₁_pos : 0 < K₁ := ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))
    have hK₁_ne : K₁ ≠ ∞ := ENNReal.ofReal_ne_top
    have hπ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal Real.pi := ENNReal.ofReal_pos.mpr Real.pi_pos
    have hpt : ∀ u ∈ ball c (t / 8), ‖h u‖ₑ ^ p ≤ K₁⁻¹ * I_p := by
      intro u hu
      have hsub : ball u (t / 8) ⊆ ball c (t / 4) := by
        intro w hw
        rw [Metric.mem_ball] at hu hw ⊢
        calc dist w c ≤ dist w u + dist u c := dist_triangle w u c
          _ < t / 8 + t / 8 := add_lt_add hw hu
          _ = t / 4 := by ring
      have hloc := local_ball_power hp (show 0 < t / 16 by positivity) (show t / 16 < t / 8 by linarith)
        (hh.mono hsub)
      have hsub16 : closedBall u (t / 16) ⊆ ball u (t / 8) := closedBall_subset_ball (by linarith)
      have hcont : ContinuousOn (fun w => ‖h w‖ ^ p) (closedBall u (t / 16)) :=
        ((hh.mono hsub).mono hsub16).continuousOn.norm.rpow_const fun _ _ => Or.inr hp.le
      have hint_real : ENNReal.ofReal (∫ w in ball u (t / 16), ‖h w‖ ^ p) ≤ ENNReal.ofReal Real.pi * I_p := by
        have hle_b : ENNReal.ofReal (∫ w in ball u (t / 16), ‖h w‖ ^ p) =
            ∫⁻ w in ball u (t / 16), ENNReal.ofReal (‖h w‖ ^ p) ∂volume := by
          refine ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (ball u (t / 16))) ?_
            (Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg (h w)) p)
          exact (hcont.integrableOn_compact (isCompact_closedBall u (t / 16))).mono_set ball_subset_closedBall
        have hvol_smul : (volume : Measure ℂ) = ENNReal.ofReal Real.pi • areaMeasure := by
          unfold areaMeasure
          rw [smul_smul, ENNReal.mul_inv_cancel hπ_pos.ne' ENNReal.ofReal_ne_top, one_smul]
        rw [hle_b]
        calc (∫⁻ w in ball u (t / 16), ENNReal.ofReal (‖h w‖ ^ p) ∂volume)
          = ∫⁻ w in ball u (t / 16), ‖h w‖ₑ ^ p ∂(ENNReal.ofReal Real.pi • areaMeasure) := by
              rw [hvol_smul]
              refine lintegral_congr fun w => ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
          _ = ENNReal.ofReal Real.pi * ∫⁻ w in ball u (t / 16), ‖h w‖ₑ ^ p ∂areaMeasure := by
              rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
          _ ≤ ENNReal.ofReal Real.pi * I_p :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set (subset_trans ball_subset_closedBall (hsub16.trans hsub))) zero_le
      have hmul_le : ENNReal.ofReal Real.pi * (K₁ * ‖h u‖ₑ ^ p) ≤ ENNReal.ofReal Real.pi * I_p := by
        calc ENNReal.ofReal Real.pi * (K₁ * ‖h u‖ₑ ^ p)
          = ENNReal.ofReal (Real.pi * (t / 16) ^ 2 * ‖h u‖ ^ p) := by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
                ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]
          _ ≤ ENNReal.ofReal (∫ w in ball u (t / 16), ‖h w‖ ^ p) := ENNReal.ofReal_le_ofReal hloc
          _ ≤ ENNReal.ofReal Real.pi * I_p := hint_real
      have hcancel : K₁ * ‖h u‖ₑ ^ p ≤ I_p := by
        have hm := mul_le_mul_of_nonneg_left hmul_le (zero_le : 0 ≤ (ENNReal.ofReal Real.pi)⁻¹)
        rwa [← mul_assoc (ENNReal.ofReal Real.pi)⁻¹, ← mul_assoc (ENNReal.ofReal Real.pi)⁻¹,
          ENNReal.inv_mul_cancel hπ_pos.ne' ENNReal.ofReal_ne_top, one_mul, one_mul] at hm
      calc ‖h u‖ₑ ^ p = K₁⁻¹ * (K₁ * ‖h u‖ₑ ^ p) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hK₁_pos.ne' hK₁_ne, one_mul]
        _ ≤ K₁⁻¹ * I_p := mul_le_mul_of_nonneg_left hcancel zero_le
    have hpt2 : ∀ u ∈ ball c (t / 8), ‖h u‖ₑ ^ (2 : ℝ) ≤ (K₁⁻¹ * I_p) ^ (2 / p) := by
      intro u hu
      have hpow := ENNReal.rpow_le_rpow (hpt u hu) (show 0 ≤ 2 / p by positivity)
      rwa [← ENNReal.rpow_mul, mul_div_cancel₀ 2 hp.ne'] at hpow
    have hint2 : (∫⁻ u in ball c (t / 8), ‖h u‖ₑ ^ 2 ∂areaMeasure) ≤
        ENNReal.ofReal ((t / 8) ^ 2) * (K₁⁻¹ * I_p) ^ (2 / p) := by
      have hvol : areaMeasure (ball c (t / 8)) = ENNReal.ofReal ((t / 8) ^ 2) := by
        unfold areaMeasure
        rw [smul_apply, smul_eq_mul, Complex.volume_ball c (t / 8),
          show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by rw [← ENNReal.ofReal_coe_nnreal]; rfl,
          mul_left_comm, ENNReal.inv_mul_cancel hπ_pos.ne' ENNReal.ofReal_ne_top, mul_one,
          ← ENNReal.ofReal_pow (by positivity)]
      calc ∫⁻ u in ball c (t / 8), ‖h u‖ₑ ^ 2 ∂areaMeasure
        = ∫⁻ u in ball c (t / 8), ‖h u‖ₑ ^ (2 : ℝ) ∂areaMeasure := by simp
        _ ≤ ∫⁻ _ in ball c (t / 8), (K₁⁻¹ * I_p) ^ (2 / p) ∂areaMeasure :=
            setLIntegral_mono' measurableSet_ball hpt2
        _ = (K₁⁻¹ * I_p) ^ (2 / p) * areaMeasure (ball c (t / 8)) := by simp
        _ = ENNReal.ofReal ((t / 8) ^ 2) * (K₁⁻¹ * I_p) ^ (2 / p) := by rw [hvol, mul_comm]
    have hpowp2 := ENNReal.rpow_le_rpow hint2 (show 0 ≤ p / 2 by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 / p) * (p / 2) = 1 by field_simp [hp.ne'], ENNReal.rpow_one] at hpowp2
    refine hpowp2.trans_eq ?_
    rw [← mul_assoc, ENNReal.ofReal_div_of_pos (sq_pos_of_pos (by positivity)),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), div_eq_mul_inv]
    rfl

/-- One-variable Cauchy derivative bound at an interior point `w₀ ∈ unitDisc`. -/
lemma oneVar_holo_deriv_sphere_le {p : ℝ} (hp : 0 < p) {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    let r_c : ℝ := (1 - ‖w₀‖) / 4
    let R₁ : ℝ := (3 + ‖w₀‖) / 4
    let C_fac : ℝ := (R₁ ^ 2 / (r_c / 2) ^ 2) / r_c ^ p
    ‖deriv h w₀‖ₑ ^ p ≤
      ENNReal.ofReal C_fac * ∫⁻ t : Circle1, ‖h (boundaryPoint t)‖ₑ ^ p ∂haar1 := by
  dsimp only
  let r_c : ℝ := (1 - ‖w₀‖) / 4
  have hrc : 0 < r_c := by unfold r_c; linarith
  let R₁ : ℝ := (3 + ‖w₀‖) / 4
  have hR₁_pos : 0 < R₁ := by unfold R₁; linarith [norm_nonneg w₀]
  have hR₁_lt : R₁ < 1 := by unfold R₁; linarith
  let C_fac : ℝ := (R₁ ^ 2 / (r_c / 2) ^ 2) / r_c ^ p
  have hC_pos : 0 < C_fac := by positivity
  let I_h : ℝ := ∫ t : Circle1, ‖h (boundaryPoint t)‖ ^ p ∂haar1
  have hI_nonneg : 0 ≤ I_h := integral_nonneg fun _ => by positivity
  have hrot_le : rotMean h p R₁ ≤ I_h := by
    let rv : ℕ → ℝ := fun n => max R₁ (1 - (1 : ℝ) / ((n : ℝ) + 2))
    have hrv_pos : ∀ n, 0 < rv n := fun n => lt_of_lt_of_le hR₁_pos (le_max_left _ _)
    have hrv_lt : ∀ n, rv n < 1 := fun n =>
      max_lt hR₁_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])
    let rseq : ℕ → Radius := fun n => ⟨rv n, hrv_pos n, hrv_lt n⟩
    have hmono : ∀ n, rotMean h p R₁ ≤ rotMean h p (rseq n).val := fun n =>
      rot_mono hh.differentiableOn hp (r := ⟨R₁, hR₁_pos, hR₁_lt⟩) (R := rseq n)
        (Subtype.coe_le_coe.mp (le_max_left R₁ _))
    have hrad : Tendsto (fun n : ℕ => (rseq n).val) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
        convert h1 using 2
        push_cast; ring
      rw [sub_zero] at hsub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
        (fun n => le_max_right R₁ _) (fun n => (hrv_lt n).le)
    have hcont_h : ∀ r : ℝ, Continuous (fun t : Circle1 => ‖h ((r : ℂ) * boundaryPoint t)‖ ^ p) := fun r =>
      (hh.continuous.comp (continuous_const.mul (fourier (T := (1 : ℝ)) 1).continuous)).norm.rpow_const
        (fun _ => Or.inr hp.le)
    obtain ⟨M_b, hM_b⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hh.continuous.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le))
    have htend : Tendsto (fun n : ℕ => rotMean h p (rseq n).val) atTop (𝓝 I_h) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M_b)
        (fun n => (hcont_h _).aestronglyMeasurable) (integrable_const M_b) (fun n => Eventually.of_forall fun t => ?_) ?_
      · have hb : ‖boundaryPoint t‖ = 1 := Circle.norm_coe _
        have hmem : ((rseq n).val : ℂ) * boundaryPoint t ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hrv_pos n)]
          exact (hrv_lt n).le
        have hbd := hM_b _ hmem
        simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using hbd
      · refine Eventually.of_forall fun t => ?_
        have hc1 : Continuous (fun r : ℝ => ‖h ((r : ℂ) * boundaryPoint t)‖ ^ p) :=
          (hh.continuous.comp ((continuous_ofReal).mul continuous_const)).norm.rpow_const
            (fun _ => Or.inr hp.le)
        have hcomp : Tendsto (fun n : ℕ => ‖h (((rseq n).val : ℂ) * boundaryPoint t)‖ ^ p) atTop
            (𝓝 (‖h (((1 : ℝ) : ℂ) * boundaryPoint t)‖ ^ p)) := (hc1.tendsto 1).comp hrad
        simpa using hcomp
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hmono
  have hsphere : ∀ ζ ∈ sphere w₀ r_c, ‖h ζ‖ ^ p ≤ (R₁ ^ 2 / (r_c / 2) ^ 2) * I_h := by
    intro ζ hζ
    have hsub_ball : ball ζ (r_c / 2) ⊆ ball 0 R₁ := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      have hζw : dist ζ w₀ = r_c := by simpa [mem_sphere_iff_norm, dist_eq_norm] using hζ
      calc dist z 0 ≤ dist z ζ + dist ζ w₀ + dist w₀ 0 := by
            linarith [dist_triangle z ζ w₀, dist_triangle z w₀ 0]
        _ < r_c / 2 + r_c + ‖w₀‖ := by
            rw [hζw, dist_zero_right]; linarith
        _ < R₁ := by unfold r_c R₁; linarith
    have hloc := local_ball_power hp (show 0 < r_c / 2 by positivity) (show r_c / 2 < r_c by linarith)
      hh.differentiableOn (z := ζ)
    have hcont_int : ContinuousOn (fun w => ‖h w‖ ^ p) (closedBall 0 R₁) :=
      hh.continuous.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)
    have hint_mono : ∫ w in ball ζ (r_c / 2), ‖h w‖ ^ p ≤ ∫ w in ball 0 R₁, ‖h w‖ ^ p :=
      setIntegral_mono_set ((hcont_int.integrableOn_compact (isCompact_closedBall 0 R₁)).mono_set ball_subset_closedBall)
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ hz => hsub_ball hz)
    have hrot_bd := ball_zero_power_le_rotMean hp hh.differentiableOn ⟨R₁, hR₁_pos, hR₁_lt⟩ hR₁_pos
    have hπ_pos : 0 < Real.pi * (r_c / 2) ^ 2 := by positivity
    have hcomb : Real.pi * (r_c / 2) ^ 2 * ‖h ζ‖ ^ p ≤ Real.pi * R₁ ^ 2 * I_h := by
      calc Real.pi * (r_c / 2) ^ 2 * ‖h ζ‖ ^ p
        ≤ ∫ w in ball ζ (r_c / 2), ‖h w‖ ^ p := hloc
        _ ≤ ∫ w in ball 0 R₁, ‖h w‖ ^ p := hint_mono
        _ ≤ Real.pi * R₁ ^ 2 * rotMean h p R₁ := hrot_bd
        _ ≤ Real.pi * R₁ ^ 2 * I_h := mul_le_mul_of_nonneg_left hrot_le (by positivity)
    calc ‖h ζ‖ ^ p
      = (Real.pi * (r_c / 2) ^ 2)⁻¹ * (Real.pi * (r_c / 2) ^ 2 * ‖h ζ‖ ^ p) := by
          rw [← mul_assoc, inv_mul_cancel₀ hπ_pos.ne', one_mul]
      _ ≤ (Real.pi * (r_c / 2) ^ 2)⁻¹ * (Real.pi * R₁ ^ 2 * I_h) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (R₁ ^ 2 / (r_c / 2) ^ 2) * I_h := by
          field_simp [Real.pi_pos.ne']
  let M_s : ℝ := ((R₁ ^ 2 / (r_c / 2) ^ 2) * I_h) ^ (1 / p)
  have hsphere' : ∀ ζ ∈ sphere w₀ r_c, ‖h ζ‖ ≤ M_s := by
    intro ζ hζ
    have hp1 := hsphere ζ hζ
    have hrp := Real.rpow_le_rpow (by positivity) hp1 (show 0 ≤ 1 / p by positivity)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hrp
  have hderiv_norm := norm_deriv_le_of_forall_mem_sphere_norm_le hrc hh.diffContOnCl hsphere'
  have hderiv_p : ‖deriv h w₀‖ ^ p ≤ C_fac * I_h := by
    have h1 := Real.rpow_le_rpow (norm_nonneg _) hderiv_norm hp.le
    rw [Real.div_rpow (Real.rpow_nonneg (by positivity) _) hrc.le,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
    refine h1.trans_eq ?_
    simp only [C_fac, div_eq_mul_inv]; ring
  have he_int : ENNReal.ofReal I_h =
      ∫⁻ t : Circle1, ‖h (boundaryPoint t)‖ₑ ^ p ∂haar1 := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr fun t => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    · exact ((hh.continuous.comp (fourier (T := (1 : ℝ)) 1).continuous).norm.rpow_const
        (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact Eventually.of_forall fun t => Real.rpow_nonneg (norm_nonneg (h (boundaryPoint t))) p
  calc ‖deriv h w₀‖ₑ ^ p
    = ENNReal.ofReal (‖deriv h w₀‖ ^ p) := by rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    _ ≤ ENNReal.ofReal (C_fac * I_h) := ENNReal.ofReal_le_ofReal hderiv_p
    _ = ENNReal.ofReal C_fac * ENNReal.ofReal I_h := ENNReal.ofReal_mul hC_pos.le
    _ = ENNReal.ofReal C_fac * ∫⁻ t : Circle1, ‖h (boundaryPoint t)‖ₑ ^ p ∂haar1 := by
        rw [he_int]

/-- One-variable Cauchy derivative bound on `L^p(𝕋^d)` slices for multivariate
polynomials. -/
theorem polyHardy_oneVar_deriv_slice_bound {d : ℕ} {p : ℝ} (hp : 0 < p)
    (j : Fin (d + 1)) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (F : MvPolynomial (Fin (d + 1)) ℂ),
      (∫⁻ v : Torus d,
        ‖deriv (fun u => MvPolynomial.eval (j.insertNth u (boundaryValues v)) F) w₀‖ₑ ^ p ∂torusMeasure d) ≤
        C * polyHardy p (fun z => MvPolynomial.eval z F) := by
  let r_c : ℝ := (1 - ‖w₀‖) / 4
  let R₁ : ℝ := (3 + ‖w₀‖) / 4
  let C_fac : ℝ := (R₁ ^ 2 / (r_c / 2) ^ 2) / r_c ^ p
  refine ⟨ENNReal.ofReal C_fac, ENNReal.ofReal_ne_top, fun F => ?_⟩
  have hslice_pt : ∀ v : Torus d,
      ‖deriv (fun u => MvPolynomial.eval (j.insertNth u (boundaryValues v)) F) w₀‖ₑ ^ p ≤
        ENNReal.ofReal C_fac *
          ∫⁻ t : Circle1, ‖MvPolynomial.eval (j.insertNth (boundaryPoint t) (boundaryValues v)) F‖ₑ ^ p ∂haar1 := by
    intro v
    have hh_diff : Differentiable ℂ (fun u => MvPolynomial.eval (j.insertNth u (boundaryValues v)) F) := by
      refine (differentiable_mvPolynomial_eval F).comp (differentiable_pi.mpr fun k => ?_)
      by_cases hk : k = j
      · subst hk
        have hfun : (fun u => k.insertNth (α := fun _ => ℂ) u (boundaryValues v) k) = fun u => u :=
          funext fun u => Fin.insertNth_apply_same (α := fun _ => ℂ) k u (boundaryValues v)
        rw [hfun]; exact differentiable_id
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        have hfun : (fun u => j.insertNth (α := fun _ => ℂ) u (boundaryValues v) (j.succAbove i)) =
            fun _ => boundaryValues v i :=
          funext fun u => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) j u (boundaryValues v) i
        rw [hfun]; exact differentiable_const _
    exact oneVar_holo_deriv_sphere_le hp hh_diff hw₀
  have hmeas_b : Measurable (fun u : Torus (d + 1) => ‖MvPolynomial.eval (boundaryValues u) F‖ₑ ^ p) :=
    ((differentiable_mvPolynomial_eval F).continuous.comp
      (continuous_pi fun k => (fourier (T := (1 : ℝ)) 1).continuous.comp (continuous_apply k))).measurable.eNorm.pow_const p
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Circle1) j
  have hmp : MeasurePreserving e (torusMeasure (d + 1)) (haar1.prod (torusMeasure d)) :=
    measurePreserving_piFinSuccAbove (fun _ => haar1) j
  have hmeas_prod : Measurable (fun a : Circle1 × Torus d => ‖MvPolynomial.eval (boundaryValues (e.symm a)) F‖ₑ ^ p) :=
    hmeas_b.comp e.symm.measurable
  have hsymm_eq : ∀ (t : Circle1) (v : Torus d),
      boundaryValues (e.symm (t, v)) = j.insertNth (boundaryPoint t) (boundaryValues v) := by
    intro t v
    ext k
    by_cases hk : k = j
    · subst hk
      dsimp only [boundaryValues]
      rw [Fin.insertNth_apply_same (α := fun _ => ℂ)]
      exact congrArg boundaryPoint (Fin.insertNth_apply_same (α := fun _ => Circle1) k t v)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      dsimp only [boundaryValues]
      rw [Fin.insertNth_apply_succAbove (α := fun _ => ℂ)]
      exact congrArg boundaryPoint (Fin.insertNth_apply_succAbove (α := fun _ => Circle1) j t v i)
  calc (∫⁻ v : Torus d,
        ‖deriv (fun u => MvPolynomial.eval (j.insertNth u (boundaryValues v)) F) w₀‖ₑ ^ p ∂torusMeasure d)
    ≤ ∫⁻ v : Torus d, ENNReal.ofReal C_fac *
        ∫⁻ t : Circle1, ‖MvPolynomial.eval (j.insertNth (boundaryPoint t) (boundaryValues v)) F‖ₑ ^ p ∂haar1 ∂torusMeasure d :=
        lintegral_mono hslice_pt
    _ = ENNReal.ofReal C_fac * ∫⁻ v : Torus d, ∫⁻ t : Circle1,
          ‖MvPolynomial.eval (boundaryValues (e.symm (t, v))) F‖ₑ ^ p ∂haar1 ∂torusMeasure d := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        refine lintegral_congr fun v => lintegral_congr fun t => ?_
        rw [hsymm_eq t v]
    _ = ENNReal.ofReal C_fac * ∫⁻ a : Circle1 × Torus d,
          ‖MvPolynomial.eval (boundaryValues (e.symm a)) F‖ₑ ^ p ∂(haar1.prod (torusMeasure d)) := by
        rw [lintegral_prod_symm _ hmeas_prod.aemeasurable]
    _ = ENNReal.ofReal C_fac * ∫⁻ u : Torus (d + 1),
          ‖MvPolynomial.eval (boundaryValues u) F‖ₑ ^ p ∂torusMeasure (d + 1) := by
        rw [← hmp.symm.lintegral_comp hmeas_b]
    _ = ENNReal.ofReal C_fac * polyHardy p (fun z => MvPolynomial.eval z F) := by
        have hray1 : (∫⁻ u : Torus (d + 1), ‖MvPolynomial.eval (boundaryValues u) F‖ₑ ^ p ∂torusMeasure (d + 1)) =
            ∫⁻ u : Torus (d + 1), ‖MvPolynomial.eval (ray u 1) F‖ₑ ^ p ∂torusMeasure (d + 1) := by
          simp_rw [ray_one_eq_boundaryValues]
        rw [hray1]
        exact congrArg (ENNReal.ofReal C_fac * ·)
          (hardy_closed_boundary (differentiable_mvPolynomial_eval F).differentiableOn
            (differentiable_mvPolynomial_eval F).continuous.continuousOn hp).symm

/-- If a sequence of multivariate polynomials converges locally uniformly to `0` on
`polydisc (d + 1)`, then for any fixed interior coordinate `w₀ ∈ unitDisc`, its
`j`-th partial derivative slices converge locally uniformly to `0` on `polydisc d`. -/
theorem polyHardy_oneVar_deriv_slice_null {d : ℕ}
    (Q : ℕ → MvPolynomial (Fin (d + 1)) ℂ)
    (hnull : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      TendstoUniformlyOn (fun n z => MvPolynomial.eval z (Q n)) (fun _ => (0 : ℂ)) atTop
        {z : Fin (d + 1) → ℂ | ∀ k, ‖z k‖ ≤ ρ})
    (j : Fin (d + 1)) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
      TendstoUniformlyOn (fun n v => deriv (fun u => MvPolynomial.eval (j.insertNth u v) (Q n)) w₀)
        (fun _ => (0 : ℂ)) atTop {v : Fin d → ℂ | ∀ k, ‖v k‖ ≤ ρ} := by
  intro ρ hρ0 hρ1
  let r_c : ℝ := (1 - ‖w₀‖) / 4
  have hrc : 0 < r_c := by unfold r_c; linarith
  let ρ₁ : ℝ := max (‖w₀‖ + r_c) ρ
  have hρ₁_0 : 0 ≤ ρ₁ := le_trans hρ0 (le_max_right _ _)
  have hρ₁_lt : ρ₁ < 1 := max_lt (by unfold r_c; linarith) hρ1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hnull ρ₁ hρ₁_0 hρ₁_lt) (r_c * (ε / 2)) (mul_pos hrc (half_pos hε)))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn v hv => ?_⟩
  let h : ℂ → ℂ := fun u => MvPolynomial.eval (j.insertNth u v) (Q n)
  have hh_diff : Differentiable ℂ h := by
    refine (differentiable_mvPolynomial_eval (Q n)).comp (differentiable_pi.mpr fun k => ?_)
    by_cases hk : k = j
    · subst hk
      have hfun : (fun u => k.insertNth (α := fun _ => ℂ) u v k) = fun u => u :=
        funext fun u => Fin.insertNth_apply_same (α := fun _ => ℂ) k u v
      rw [hfun]; exact differentiable_id
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      have hfun : (fun u => j.insertNth (α := fun _ => ℂ) u v (j.succAbove i)) = fun _ => v i :=
        funext fun u => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) j u v i
      rw [hfun]; exact differentiable_const _
  have hsphere : ∀ ζ ∈ sphere w₀ r_c, ‖h ζ‖ ≤ r_c * (ε / 2) := by
    intro ζ hζ
    have hmem : j.insertNth ζ v ∈ {z : Fin (d + 1) → ℂ | ∀ k, ‖z k‖ ≤ ρ₁} := by
      intro k
      by_cases hk : k = j
      · subst hk; rw [Fin.insertNth_apply_same]
        have hζn : ‖ζ‖ ≤ ‖w₀‖ + r_c := by
          have hdist : ‖ζ - w₀‖ = r_c := by simpa [mem_sphere_iff_norm] using hζ
          calc ‖ζ‖ = ‖(ζ - w₀) + w₀‖ := by ring_nf
            _ ≤ ‖ζ - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ = ‖w₀‖ + r_c := by linarith
        exact hζn.trans (le_max_left _ _)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
        exact (hv i).trans (le_max_right _ _)
    have hd := hN n hn (j.insertNth ζ v) hmem
    rw [dist_zero_left] at hd
    exact hd.le
  have hderiv := norm_deriv_le_of_forall_mem_sphere_norm_le hrc hh_diff.diffContOnCl hsphere
  rw [dist_zero_left]
  calc ‖deriv h w₀‖ ≤ (r_c * (ε / 2)) / r_c := hderiv
    _ = ε / 2 := by rw [mul_div_cancel_left₀ _ hrc.ne']
    _ < ε := half_lt_self hε

end
end PolydiscLean

