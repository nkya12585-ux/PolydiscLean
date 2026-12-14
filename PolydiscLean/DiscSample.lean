import PolydiscLean.DiscPatch
open MeasureTheory Filter Set Metric
open scoped Topology
namespace PolydiscLean
noncomputable section

def discMean (F : DiscPoint → ℝ) (p : ℂ → DiscPoint) :=
  ∫ x, F (p (boundaryPoint x)) ∂haar1

def discDoubleMean (F : DiscPoint → ℝ) (v : Torus2 → DiscPoint) :=
  ∫ x : Circle1, ∫ y : Circle1, F (v (x,y)) ∂haar1 ∂haar1

theorem discMean_near {p q : Circle1 → DiscPoint} (hp : Continuous p) (hq : Continuous q)
    {F : DiscPoint → ℝ} (hf : Continuous F) {ε : ℝ}
    (h : ∀ x, dist (F (p x)) (F (q x)) ≤ ε) :
    dist (∫ x, F (p x) ∂haar1) (∫ x, F (q x) ∂haar1) ≤ ε := by
  have hi : Integrable (fun x => F (p x)) haar1 := compact_integrable (hf.comp hp)
  have hj : Integrable (fun x => F (q x)) haar1 := compact_integrable (hf.comp hq)
  rw [dist_eq_norm,← integral_sub hi hj]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi.sub hj).norm (integrable_const ε) ?_).trans_eq (by simp)
  exact fun x => (dist_eq_norm _ _).symm.le.trans (h x)

set_option maxHeartbeats 550000 in
theorem discSample {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
    (hf : ∀ i, Continuous (F i)) {v : Torus2 → DiscPoint} (hv : Continuous v)
    {R : ℝ} (hr : ∀ z, ‖v z‖ < R) {a : DiscPoint}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ Q : ℂ → DiscPoint, DiscPoly Q ∧ Q 0 = a ∧
      ∀ x, dist (Q (boundaryPoint x)) (v (x,fastCircle.wave n x)) < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ → DiscPoint, DiscPoly Q ∧ Q 0 = a ∧ (∀ x, ‖Q (boundaryPoint x)‖ < R) ∧
      ∀ i, dist (discMean (F i) Q) (discDoubleMean (F i) v) < ε := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hv.norm.continuousOn
  have hu : UniformContinuousOn (fun x => fun i => F i x) (closedBall 0 R) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (continuous_pi hf).continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  have hl (i) : ∀ᶠ n in atTop,
      dist (∫ x, F i (v (x,fastCircle.wave n x)) ∂haar1) (discDoubleMean (F i) v) < ε/2 :=
    Metric.tendsto_nhds.mp (fastCircle.average haar1 ((hf i).comp hv)) _ (half_pos hε)
  obtain ⟨n,⟨Q,hQ,h0,hq⟩,hn⟩ := ((h (min δ (R-‖v z‖))
    (lt_min hδ (sub_pos.mpr (hr z)))).and (eventually_all.mpr hl)).exists
  let u := fun x => v (x,fastCircle.wave n x)
  have hb (x) : ‖Q (boundaryPoint x)‖ < R := by
    have ht : ‖u x‖ ≤ ‖v z‖ := hz (mem_univ _)
    have hs : dist (Q (boundaryPoint x)) (u x) < R-‖v z‖ := (lt_min_iff.mp (hq x)).2
    rw [dist_eq_norm] at hs
    linarith [norm_sub_norm_le (Q (boundaryPoint x)) (u x)]
  refine ⟨Q,hQ,h0,hb,fun i => ?_⟩
  have hm : dist (discMean (F i) Q) (∫ x, F i (u x) ∂haar1) ≤ ε/2 := by
    refine discMean_near (hQ.diff.continuous.comp continuous_boundaryPoint)
      (hv.comp (continuous_id.prodMk (fastCircle.wave_cont n))) (hf i) ?_
    intro x
    have hh := hd _ (show Q (boundaryPoint x) ∈ closedBall (0:DiscPoint) R by simpa using (hb x).le)
      _ (show u x ∈ closedBall (0:DiscPoint) R by simpa [u] using (hr (x,fastCircle.wave n x)).le)
      (lt_min_iff.mp (hq x)).1
    exact (dist_le_pi_dist (fun j => F j (Q (boundaryPoint x))) (fun j => F j (u x)) i).trans hh.le
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hm (hn i)).trans_eq (add_halves ε))

end
end PolydiscLean

