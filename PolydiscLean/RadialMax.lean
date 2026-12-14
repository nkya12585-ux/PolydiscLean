import PolydiscLean.Submean
open Real Metric Set MeasureTheory
namespace PolydiscLean
theorem radial_max {F : ℂ → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall 0 R))
    (hr : ∀ z, F z = F (‖z‖ : ℂ))
    (hs : ∀ x : ℝ, 0 ≤ x → x < R → F x ≤ circleAverage F x (R-x))
    {r : ℝ} (h : r ∈ Icc 0 R) : F r ≤ F R := by
  have q : ContinuousOn (fun x : ℝ => F x) (Icc 0 R) := by
    apply hF.comp Complex.continuous_ofReal.continuousOn
    intro x hx
    simpa [mem_closedBall,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  obtain ⟨x,hx,b⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR.le) q
  apply (b h).trans
  by_contra! e
  change F (R:ℂ) < F (x:ℂ) at e
  have hxR : x < R := lt_of_le_of_ne hx.2 (by intro eq; subst x; exact lt_irrefl _ e)
  have mem (θ : ℝ) : circleMap x (R-x) θ ∈ closedBall (0:ℂ) R := by
    rw [mem_closedBall,dist_zero_right]
    have h₁ := circleMap_mem_sphere' (x:ℂ) (R-x) θ
    rw [mem_sphere,dist_eq_norm,abs_of_pos (sub_pos.mpr hxR)] at h₁
    have h₂ := norm_sub_norm_le (circleMap x (R-x) θ) (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] at h₂
    linarith
  have lt : circleAverage F x (R-x) < circleAverage (fun _ => F x) x (R-x) := by
    unfold circleAverage
    simp only [smul_eq_mul]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by positivity) (hF.comp (continuous_circleMap _ _).continuousOn (fun θ _ => mem θ))
      continuousOn_const
    · intro θ _
      rw [Function.comp_apply,hr (circleMap _ _ _)]
      exact b ⟨norm_nonneg _,by simpa [mem_closedBall] using mem θ⟩
    · refine ⟨0,⟨le_rfl,by positivity⟩,?_⟩
      simpa [circleMap] using e
  rw [circleAverage_const] at lt
  exact (hs x hx.1 hxR).not_gt lt
end PolydiscLean
