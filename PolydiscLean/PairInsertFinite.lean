import PolydiscLean.PairStripUpper
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem pairInsert_finite {ι : Type} [Fintype ι] {p : DiscPoint → DiscPoint} (hp : PairPoly p)
    {F : ι → DiscPoint → ℝ} {b : ι → ℝ} {R : ℝ}
    (hr : ∀ x, ‖p (pairPoint x)‖ < R) (hf : ∀ i, Continuous (F i))
    {J : Set Torus2} (hj : PairStrip J)
    (h : ∀ x ∈ J, ∃ f, DiscTrial R (p (pairPoint x)) f ∧ ∀ i, discMean (F i) f < b i)
    {ε η : ℝ} (he : 0 < ε) (hη : 0 < η) :
    ∃ Q, PairPoly Q ∧ (∀ w, pairFixed w → Q w = p w) ∧ (∀ x, ‖Q (pairPoint x)‖ < R) ∧
      (∀ x ∉ J, dist (Q (pairPoint x)) (p (pairPoint x)) < η) ∧
      ∀ i, stripMean J (F i) (Q ∘ pairPoint) ≤ haar2.real J * (b i + 2*ε) := by
  obtain ⟨C,hc,hb⟩ := pairStrip_bound hf R b
  obtain ⟨v,S,hv,hv',ho,ha,hs,hm,hl⟩ := pairApprox_good hp hr hf hj h
    (div_pos (mul_pos hj.pos he) hc)
  obtain ⟨Q,hQ,h0,hR,hout,ht⟩ := pairSample hf hv hv' hj.meas hj.pos ho ha he hη
  refine ⟨Q,hQ,h0,hR,hout,fun i => ?_⟩
  have hu := pairStrip_upper hj.meas hs (pairAverage_cont ((hf i).comp hv))
    (fun x hx => (hl x hx i).le) (hb v hv hv' i)
  have hh := ht i
  rw [Real.dist_eq,abs_lt] at hh
  linarith [hh.2,(lt_div_iff₀ hc).mp hm]

end
end PolydiscLean
