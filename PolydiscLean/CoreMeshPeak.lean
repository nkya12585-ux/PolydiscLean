import PolydiscLean.CollarPeakSplit

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem mesh_derivative_uniform {d : ℕ} {Q : ℕ → MvPolynomial (Fin (d+1)) ℂ}
    (hnull : LocallyNullPolynomials Q) (j : Fin (d+1)) {ρ R : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR : R < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v ∈ polydiscCore d ρ, ∀ w₀ : ℂ, ‖w₀‖ ≤ R →
      ‖deriv (fun u => ((slicePoly j (Q n)).map (MvPolynomial.eval v)).eval u) w₀‖ ≤ ε := by
  let r_c := (1 - R) / 4
  have hrc : 0 < r_c := by unfold r_c; linarith
  let ρ₁ := max (R + r_c) ρ
  have hlt : ρ₁ < 1 := max_lt (by unfold r_c; linarith) hρ1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hnull ρ₁ (hρ0.trans (le_max_right _ _)) hlt) _ (mul_pos hrc hε)] with n hN
  intro v hv w₀ hw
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
  have hsphere : ∀ ζ ∈ sphere w₀ r_c, ‖h ζ‖ ≤ r_c * ε := by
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
        exact hζn.trans ((add_le_add_left hw _).trans (le_max_left _ _))
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]
        exact (hv i).trans (le_max_right _ _)
    have hd := hN (j.insertNth ζ v) hmem
    rw [dist_zero_left] at hd
    exact hd.le
  have he : h = fun u => ((slicePoly j (Q n)).map (MvPolynomial.eval v)).eval u := by
    funext u
    simpa only [h, Fin.insertNth_apply_same, Fin.removeNth_insertNth] using
      (slicePoly_eval j (Q n) (j.insertNth u v))
  rw [← he]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hrc hh_diff.diffContOnCl hsphere).trans
    (mul_div_cancel_left₀ _ hrc.ne').le

theorem mesh_cell_peak_small {d : ℕ} {Q : ℕ → MvPolynomial (Fin (d+1)) ℂ}
    (hnull : LocallyNullPolynomials Q) (j : Fin (d+1)) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (q : ℕ × ℤ × ℤ) (hq : q.2 ∈ activeMesh q.1)
    {ε : ℝ} (hε : 0 < ε) :
    let t := scaleWidth q.1
    let c := cellCenter q
    ∀ᶠ n in atTop, ∀ w ∈ polydiscCore (d+1) ρ, ∀ (L k : ℕ)
      (P : Fin k → MvPolynomial (Fin d) ℂ),
      (∀ v, ∑ i, ‖MvPolynomial.eval v (P i)‖ ^ 2 =
        ∫ z in ball c (t / 8),
          ‖deriv (fun u => ((slicePoly j (Q n)).map (MvPolynomial.eval v)).eval u) z‖ ^ 2
            ∂areaMeasure) →
      ∑ i, ‖polynomialWindowPeak j (cellArcAngle q) t L (P i) w‖ ^ 2 ≤ ε ^ 2 := by
  intro t c
  have ht : 0 < t := scaleWidth_pos _
  have ht1 : t ≤ 1 := scaleWidth_le_one _
  have hc : t / 2 < 1 - ‖c‖ := (cellCenter_mem_of_active hq).1.1
  have hR : ‖c‖ + t / 8 < 1 := by linarith
  filter_upwards [mesh_derivative_uniform hnull j hρ0 hρ1 hR hε] with n hn
  intro w hw L k P hP
  have hd := window_denom_lower ht ht1 (norm_boundaryPoint (cellArcAngle q))
    ((hw j).trans hρ1.le)
  have hpk : ‖windowPeak t (boundaryPoint (cellArcAngle q)) (w j) L‖ ≤ 1 := by
    unfold windowPeak
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hd (norm_nonneg _))
  refine le_trans (b := ∑ i, ‖MvPolynomial.eval (j.removeNth w) (P i)‖ ^ 2) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [polynomialWindowPeak, norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hpk) _
  rw [hP]
  have hvol : areaMeasure (ball c (t / 8)) = ENNReal.ofReal ((t / 8) ^ 2) := by
    unfold areaMeasure
    rw [Measure.smul_apply, smul_eq_mul, Complex.volume_ball c (t / 8),
      show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from by rw [← ENNReal.ofReal_coe_nnreal]; rfl,
      mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
        ENNReal.ofReal_ne_top, mul_one, ← ENNReal.ofReal_pow (by positivity)]
  have hf : areaMeasure (ball c (t / 8)) < ∞ := by rw [hvol]; exact ENNReal.ofReal_lt_top
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := ε ^ 2) hf ?_).trans ?_
  · intro z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply hn _ (fun i => hw (j.succAbove i))
    have hz' := mem_ball.mp hz
    have h := dist_triangle z c 0
    rw [dist_zero_right, dist_zero_right] at h
    linarith
  · rw [Measure.real, hvol, ENNReal.toReal_ofReal (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by positivity) (by linarith))

end
end PolydiscLean

