import PolydiscLean.PairInsertUnit
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem pairPoint_max {p : DiscPoint → DiscPoint} (hp : Differentiable ℂ p)
    {R : ℝ} (hr : ∀ x, ‖p (pairPoint x)‖ ≤ R) {w : DiscPoint} (hw : w ∈ closedPolydisc 2) :
    ‖p w‖ ≤ R := by
  have h (x : Circle1) : ‖p ![boundaryPoint x,w 1]‖ ≤ R := by
    have hd : Differentiable ℂ (fun z : ℂ => (![boundaryPoint x,z] : DiscPoint)) := by
      apply differentiable_pi.mpr
      intro j
      fin_cases j
      · exact differentiable_const _
      · exact differentiable_id
    exact disc_boundary_max (hp.comp hd) (fun y => hr (x,y)) (hw 1)
  have hd : Differentiable ℂ (fun z : ℂ => (![z,w 1] : DiscPoint)) := by
    apply differentiable_pi.mpr
    intro j
    fin_cases j
    · exact differentiable_id
    · exact differentiable_const _
  have he : (![w 0,w 1] : DiscPoint) = w := by funext j; fin_cases j <;> rfl
  have hh : ‖p ![w 0,w 1]‖ ≤ R := disc_boundary_max (hp.comp hd) h (hw 0)
  rwa [he] at hh

theorem pairPoint_open {p : DiscPoint → DiscPoint} (hp : Differentiable ℂ p)
    {R : ℝ} (hr : ∀ x, ‖p (pairPoint x)‖ < R) {w : DiscPoint} (hw : w ∈ closedPolydisc 2) :
    ‖p w‖ < R := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hp.continuous.comp pairPoint_cont).norm.continuousOn
  exact (pairPoint_max hp (fun x => hz (mem_univ x)) hw).trans_lt (hr z)

theorem pairAxis_deriv {p q : DiscPoint → DiscPoint}
    (hp : DifferentiableAt ℂ p 0) (hq : DifferentiableAt ℂ q 0)
    (h : ∀ w, ‖w‖ < 1 → (w 0 = 0 ∨ w 1 = 0) → p w = q w) :
    fderiv ℂ p 0 = fderiv ℂ q 0 := by
  have aux (v : DiscPoint) (hv : v 0 = 0 ∨ v 1 = 0) :
      fderiv ℂ p 0 v = fderiv ℂ q 0 v := by
    let l := fun z : ℂ => z • v
    have h0 : l 0 = 0 := zero_smul _ _
    have hd : HasDerivAt l v 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
    have he : p ∘ l =ᶠ[𝓝 (0:ℂ)] q ∘ l := by
      filter_upwards [(hd.continuousAt.norm.eventually (Iio_mem_nhds
        (show ‖l 0‖ < 1 by simp [h0])))] with z hz
      apply h _ hz
      rcases hv with hv|hv
      · left; simp [l,hv]
      · right; simp [l,hv]
    have hp' : DifferentiableAt ℂ p (l 0) := h0.symm ▸ hp
    have hq' : DifferentiableAt ℂ q (l 0) := h0.symm ▸ hq
    have hh := ((hp'.hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq he.symm).unique
      (hq'.hasFDerivAt.comp_hasDerivAt _ hd)
    rwa [h0] at hh
  apply ContinuousLinearMap.ext
  intro v
  have he : v = (![v 0,0] : DiscPoint) + ![0,v 1] := by
    funext i; fin_cases i <;> simp
  rw [he,map_add,map_add,aux _ (Or.inr rfl),aux _ (Or.inl rfl)]

end
end PolydiscLean
