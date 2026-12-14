import PolydiscLean.PairApprox
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem pairStrip_upper {J S : Set Torus2} (hj : MeasurableSet J) (hs : MeasurableSet S)
    {f : Torus2 → ℝ} (hf : Continuous f) {b C : ℝ}
    (h : ∀ x ∈ S, f x ≤ b) (hc : ∀ x, f x ≤ b + C) :
    (∫ x in J, f x ∂haar2) ≤ haar2.real J * b + haar2.real (J \ S) * C := by
  have hi : Integrable f haar2 := compact_integrable hf
  have ht : Integrable ((J \ S).indicator (fun _ => C)) haar2 :=
    (integrable_const _).indicator (hj.diff hs)
  have hu : (∫ x in J, f x ∂haar2) ≤
      ∫ x in J, b + (J \ S).indicator (fun _ => C) x ∂haar2 := by
    refine integral_mono_ae hi.restrict ((integrable_const b).add ht.restrict)
      ((ae_restrict_mem hj).mono fun x hx => ?_)
    simp only [Pi.add_apply]
    by_cases hx' : x ∈ S
    · simp [hx',h x hx']
    · simpa [hx,hx'] using hc x
  rw [integral_add (integrable_const _) ht.restrict,setIntegral_const,
    integral_indicator (hj.diff hs),Measure.restrict_restrict (hj.diff hs),
    inter_eq_left.mpr sdiff_subset,setIntegral_const,smul_eq_mul,smul_eq_mul] at hu
  exact hu

theorem pairStrip_bound {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
    (hf : ∀ i, Continuous (F i)) (R : ℝ) (b : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Torus2 × Circle1 → DiscPoint, Continuous v →
      (∀ z, ‖v z‖ < R) → ∀ i x, pairAverage (F i ∘ v) x ≤ b i + C := by
  have hc : Continuous (fun w => fun i => F i w - b i) :=
    continuous_pi fun i => (hf i).sub continuous_const
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : DiscPoint) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|A|+1,by positivity,fun v hv hr i x => ?_⟩
  have hi : Integrable (fun y => F i (v (x,y))) haar1 := compact_integrable
    ((hf i).comp (hv.comp (continuous_const.prodMk continuous_id)))
  refine (integral_mono hi (integrable_const (b i + (|A|+1))) ?_).trans_eq (by simp)
  intro y
  have h := (norm_le_pi_norm (fun j => F j (v (x,y)) - b j) i).trans
    (hA _ (mem_closedBall_zero_iff.mpr (hr (x,y)).le))
  rw [Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2,le_abs_self A]

end
end PolydiscLean
