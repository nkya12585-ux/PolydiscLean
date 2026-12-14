import PolydiscLean.DiscRadialPoly
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem discEnv_poly {R σ : ℝ} (hs : σ < R) {F g : DiscPoint → ℝ}
    (hf : Continuous F) (hg : Continuous g) (he : ∀ a, ‖a‖ ≤ σ → g a = discEnv R F a)
    {p : ℂ → DiscPoint} (hp : DiscPoly p) (hr : ∀ x, ‖p (boundaryPoint x)‖ ≤ σ) :
    g (p 0) ≤ discMean g p := by
  by_contra! h
  obtain ⟨q,hq,hb⟩ := discEnv_join hf hg hp (fun x => (hr x).trans_lt hs)
    (fun x => he _ (hr x)) (show 0 < (g (p 0) - discMean g p)/4 by linarith)
  have hh := discEnv_le hf hq
  rw [← he _ (disc_boundary_max hp.diff hr (z := 0) (by simp))] at hh
  linarith

set_option maxHeartbeats 600000 in
theorem discPoly_jensen {ρ σ : ℝ} (hs : ρ < σ) {g : DiscPoint → ℝ} (hg : Continuous g)
    (h : ∀ p, DiscPoly p → (∀ x, ‖p (boundaryPoint x)‖ ≤ σ) → g (p 0) ≤ discMean g p) :
    DiscJensen ρ g := by
  intro f hf hb ha
  let ε := fun n => min (σ - ρ) (1 - (radii n).val)
  have he (n) : 0 < ε n := lt_min (sub_pos.mpr hs) (sub_pos.mpr (radii n).property.2)
  choose p hp hd using fun n => discRadialPoly hf (radii n).property.1.le
    (radii n).property.2 (he n)
  have hr (n x) : ‖p n (boundaryPoint x)‖ ≤ σ := by
    have hh := hd n (boundaryPoint x) (norm_boundaryPoint x).le
    have hx := hb (((radii n).val : ℂ)*boundaryPoint x) (by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radii n).property.1,
        norm_boundaryPoint,mul_one]
      exact (radii n).property.2.le)
    have hn := abs_norm_sub_norm_le (((radii n).val : ℂ)*boundaryPoint x |> f) (p n (boundaryPoint x))
    rw [← dist_eq_norm] at hn
    linarith [(abs_le.mp hn).1,hh.trans_le (min_le_left _ _)]
  have ht (z : ℂ) (hz : ‖z‖ ≤ 1) (hc : ContinuousAt f z) :
      Tendsto (fun n => g (p n z)) atTop (𝓝 (g (f z))) := by
    have hρ : Tendsto (fun n => ((radii n).val : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp radii_tendsto
    have h1 : Tendsto (fun n => f (((radii n).val : ℂ)*z)) atTop (𝓝 (f z)) :=
      hc.tendsto.comp (by simpa only [one_mul] using hρ.mul (tendsto_const_nhds (x := z)))
    have h2 : Tendsto (fun n => f (((radii n).val : ℂ)*z) - p n z) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hh : Tendsto (fun n => 1 - (radii n).val) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub radii_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
        (fun _ => norm_nonneg _) fun n => ?_
      rw [← dist_eq_norm]
      exact (hd n z hz).le.trans (min_le_right _ _)
    apply (hg.tendsto _).comp
    simpa only [sub_zero,sub_sub_cancel] using h1.sub h2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : DiscPoint) σ).exists_bound_of_continuousOn
    hg.continuousOn
  have hi := tendsto_integral_of_dominated_convergence (μ := haar1)
    (F := fun n x => g (p n (boundaryPoint x))) (f := fun x => g (f (boundaryPoint x)))
    (fun _ => C) (fun n => (hg.comp ((hp n).diff.continuous.comp
      continuous_boundaryPoint)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => hC _ (mem_closedBall_zero_iff.mpr (hr n x)))
    (ha.mono fun x hx => ht _ (norm_boundaryPoint x).le hx)
  have ho : IsOpen unitDisc := isOpen_lt continuous_norm continuous_const
  have hz : (0 : ℂ) ∈ unitDisc := by simp [unitDisc]
  exact le_of_tendsto_of_tendsto (ht 0 (by simp) (hf.continuousOn.continuousAt
    (ho.mem_nhds hz))) hi (Eventually.of_forall fun n => h (p n) (hp n) (hr n))

end
end PolydiscLean
