import PolydiscLean.PairStripAverage
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def stripMean (J : Set Torus2) (F : DiscPoint → ℝ) (u : Torus2 → DiscPoint) :=
  ∫ x in J, F (u x) ∂haar2

theorem stripMean_near {J : Set Torus2} {p q : Torus2 → DiscPoint}
    (hp : Continuous p) (hq : Continuous q) {F : DiscPoint → ℝ} (hf : Continuous F)
    {ε : ℝ} (h : ∀ x ∈ J, dist (F (p x)) (F (q x)) ≤ ε) (hj : MeasurableSet J) :
    dist (stripMean J F p) (stripMean J F q) ≤ haar2.real J * ε := by
  have hi : Integrable (fun x => F (p x)) haar2 := compact_integrable (hf.comp hp)
  have hk : Integrable (fun x => F (q x)) haar2 := compact_integrable (hf.comp hq)
  unfold stripMean
  rw [dist_eq_norm,← integral_sub hi.restrict hk.restrict]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hi.restrict.sub hk.restrict).norm (integrable_const ε) ?_).trans_eq
    (by rw [setIntegral_const,smul_eq_mul])
  exact (ae_restrict_mem hj).mono fun x hx => (dist_eq_norm _ _).symm.le.trans (h x hx)

set_option maxHeartbeats 650000 in
theorem pairSample {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
    (hf : ∀ i, Continuous (F i)) {v : Torus2 × Circle1 → DiscPoint} (hv : Continuous v)
    {R : ℝ} (hr : ∀ z, ‖v z‖ < R) {p : DiscPoint → DiscPoint}
    {J : Set Torus2} (hj : MeasurableSet J) (hm : 0 < haar2.real J)
    (ho : ∀ x ∉ J, ∀ y, v (x,y) = p (pairPoint x))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ Q, PairPoly Q ∧
      (∀ w, pairFixed w → Q w = p w) ∧ ∀ x, dist (Q (pairPoint x)) (v (x,fastPair.wave n x)) < δ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ Q, PairPoly Q ∧ (∀ w, pairFixed w → Q w = p w) ∧ (∀ x, ‖Q (pairPoint x)‖ < R) ∧
      (∀ x ∉ J, dist (Q (pairPoint x)) (p (pairPoint x)) < η) ∧
      ∀ i, dist (stripMean J (F i) (Q ∘ pairPoint))
        (∫ x in J, pairAverage (F i ∘ v) x ∂haar2) < haar2.real J * ε := by
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hv.norm.continuousOn
  have hu : UniformContinuousOn (fun x => fun i => F i x) (closedBall 0 R) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (continuous_pi hf).continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/2) (half_pos hε)
  have hl (i) : ∀ᶠ n in atTop,
      dist (∫ x in J, F i (v (x,fastPair.wave n x)) ∂haar2)
        (∫ x in J, pairAverage (F i ∘ v) x ∂haar2) < haar2.real J * (ε/2) :=
    Metric.tendsto_nhds.mp (pairStrip_average ((hf i).comp hv) hj
      (fun x hx y => by simp [ho x hx])) _ (by positivity)
  obtain ⟨n,⟨Q,hQ,h0,hq⟩,hn⟩ := ((h (min (min δ η) (R-‖v z‖))
    (lt_min (lt_min hδ hη) (sub_pos.mpr (hr z)))).and (eventually_all.mpr hl)).exists
  let u := fun x => v (x,fastPair.wave n x)
  have hb (x) : ‖Q (pairPoint x)‖ < R := by
    have ht : ‖u x‖ ≤ ‖v z‖ := hz (mem_univ _)
    have hs : dist (Q (pairPoint x)) (u x) < R-‖v z‖ := (lt_min_iff.mp (hq x)).2
    rw [dist_eq_norm] at hs
    linarith [norm_sub_norm_le (Q (pairPoint x)) (u x)]
  refine ⟨Q,hQ,h0,hb,fun x hx => ?_,fun i => ?_⟩
  · rw [← ho x hx (fastPair.wave n x)]
    exact (lt_min_iff.mp (lt_min_iff.mp (hq x)).1).2
  have hs : dist (stripMean J (F i) (Q ∘ pairPoint)) (stripMean J (F i) u) ≤
      haar2.real J * (ε/2) := by
    refine stripMean_near (hQ.diff.continuous.comp pairPoint_cont)
      (hv.comp (continuous_id.prodMk (fastPair.wave_cont n))) (hf i) (fun x _ => ?_) hj
    have hh := hd _ (mem_closedBall_zero_iff.mpr (hb x).le)
      _ (mem_closedBall_zero_iff.mpr (hr (x,fastPair.wave n x)).le)
      (lt_min_iff.mp (lt_min_iff.mp (hq x)).1).1
    exact (dist_le_pi_dist (fun j => F j (Q (pairPoint x))) (fun j => F j (u x)) i).trans hh.le
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hs (hn i)).trans_eq (by ring))

end
end PolydiscLean
