import PolydiscLean.DiscBadUpper
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 950000 in
theorem discEnv_join {R ε : ℝ} {F g : DiscPoint → ℝ} (hf : Continuous F)
    (hg : Continuous g) {p : ℂ → DiscPoint} (hp : DiscPoly p)
    (hr : ∀ x, ‖p (boundaryPoint x)‖ < R)
    (he : ∀ x, g (p (boundaryPoint x)) = discEnv R F (p (boundaryPoint x))) (hε : 0 < ε) :
    ∃ q, DiscTrial R (p 0) q ∧ discMean F q ≤ discMean g p + 3*ε := by
  let u := p ∘ boundaryPoint
  have hu : Continuous u := hp.diff.continuous.comp continuous_boundaryPoint
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : DiscPoint) R).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.comp hu).continuousOn
  let C := |A| + |B| + 1
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨n,K,U,f,hk,ho,hs,hd,hf',hl,hm⟩ := discSelection haar1 isCompact_univ
    (P := fun x v => (∀ y, ‖discSlide u v (x,y)‖ < R) ∧
      (∫ y, F (discSlide u v (x,y)) ∂haar1) < g (u x) + ε) (Q := DiscPoly)
    (fun x _ => discEnv_local hf hg hu hr he hε x) (div_pos hε hc)
  obtain ⟨w,hw,hv,heq,_⟩ := discPatch_bumps hk ho hs hd (p := u) (f := f) hr
    (fun i x hx => (hl i x hx).1)
  let v := discPatch u w f
  have hvc : Continuous v := discPatch_cont hu hw hf'
  obtain ⟨q,hq,h0,hqr,hq'⟩ := discSample (F := fun _ : Unit => F)
    (fun _ => hf) hvc hv (fun _ h => discPatch_approx hp hw hf' h) hε
  refine ⟨q,⟨hq,h0,hqr⟩,?_⟩
  let d := fun x => ∫ y, F (v (x,y)) ∂haar1
  have hd' : Continuous d := continuous_torus_mean (hf.comp hvc)
  let S := (univ : Set Circle1) \ ⋃ i, K i
  have hS : MeasurableSet S := MeasurableSet.univ.diff
    (MeasurableSet.iUnion fun i => (hk i).measurableSet)
  have hb (x) : d x ≤ (g ∘ u) x + C := by
    have ha : ‖d x‖ ≤ A := discMean_bound
      ((hf.comp hvc).comp (continuous_const.prodMk continuous_id))
      (fun y => hA _ (mem_closedBall_zero_iff.mpr (hv (x,y)).le))
    have h := hB x (mem_univ _)
    rw [Real.norm_eq_abs] at ha h
    unfold C
    linarith [le_abs_self A,le_abs_self B,le_abs_self (d x),neg_le_abs ((g ∘ u) x)]
  have ht (x) (hx : x ∉ S) : d x ≤ (g ∘ u) x + ε := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, K i by simpa [S] using hx)
    have h (y) : v (x,y) = discSlide u (f i) (x,y) := heq i x hi y
    unfold d
    simp_rw [h]
    exact (hl i x (hs i hi)).2.le
  have hi := disc_bad_upper (μ := haar1) hε.le hc.le hS (compact_integrable hd')
    (compact_integrable (hg.comp hu)) hb ht
  change discDoubleMean F v ≤ discMean g p + ε + haar1.real S * C at hi
  have hms : haar1.real S * C < ε := (lt_div_iff₀ hc).mp hm
  have hh : dist (discMean F q) (discDoubleMean F v) < ε := hq' ()
  rw [Real.dist_eq,abs_lt] at hh
  linarith

end
end PolydiscLean

