import PolydiscLean.PairStrip
open MeasureTheory Set Metric Filter Finset
open scoped Topology
namespace PolydiscLean
noncomputable section

def PairApprox (p : DiscPoint → DiscPoint) (v : Torus2 × Circle1 → DiscPoint) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ Q, PairPoly Q ∧
      (∀ w, pairFixed w → Q w = p w) ∧ ∀ x, dist (Q (pairPoint x)) (v (x,fastPair.wave n x)) < δ

theorem pairApprox_patch {ι : Type} [Fintype ι] {p : DiscPoint → DiscPoint} (hp : PairPoly p)
    {g : ι → Torus2 → ℂ} (hg : ∀ i, Continuous (g i))
    {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i))
    (he : ∀ x y, discPatch (p ∘ pairPoint) g f ((0,x),y) = p (pairPoint (0,x))) :
    PairApprox p (discPatch (p ∘ pairPoint) g f) := by
  let h := fun i (x : Torus2) => g i x - g i (0,x.2)
  have hc (i) : Continuous (h i) :=
    (hg i).sub ((hg i).comp (continuous_const.prodMk continuous_snd))
  have hz (i x) : h i (0,x) = 0 := sub_self _
  have eq : discPatch (p ∘ pairPoint) g f = discPatch (p ∘ pairPoint) h f := by
    funext z
    have hh := he z.1.2 z.2
    simp only [discPatch,Function.comp_apply,add_eq_left] at hh
    simp only [discPatch,h,sub_smul,sum_sub_distrib,hh,sub_zero]
  rw [eq]
  exact fun _ hd => pairPatch_approx hp hc hz hf hd

theorem pairApprox_good {ι : Type} [Fintype ι] {p : DiscPoint → DiscPoint} (hp : PairPoly p)
    {F : ι → DiscPoint → ℝ} {b : ι → ℝ} {R : ℝ}
    (hr : ∀ x, ‖p (pairPoint x)‖ < R) (hf : ∀ i, Continuous (F i))
    {J : Set Torus2} (hj : PairStrip J)
    (h : ∀ x ∈ J, ∃ f, DiscTrial R (p (pairPoint x)) f ∧ ∀ i, discMean (F i) f < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (v : Torus2 × Circle1 → DiscPoint) (S : Set Torus2), Continuous v ∧
      (∀ z, ‖v z‖ < R) ∧ (∀ x ∉ J, ∀ y, v (x,y) = p (pairPoint x)) ∧ PairApprox p v ∧
      MeasurableSet S ∧ haar2.real (J \ S) < ε ∧
      ∀ x ∈ S, ∀ i, pairAverage (F i ∘ v) x < b i := by
  let u := p ∘ pairPoint
  have hu := hp.diff.continuous.comp pairPoint_cont
  obtain ⟨n,K,U,f,hk,ho,hs,hd,hf',hl,hm⟩ := hj.selection hu hf h he
  obtain ⟨w,hw,hv,heq,hoff⟩ := discPatch_bumps hk ho hs hd (p := u) (f := f) hr
    (fun i x hx => (hl i x hx).2.1)
  have hout (x) (hx : x ∉ J) : x ∉ ⋃ i, U i := by
    intro h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h'
    exact hx (hl i x hi).1
  refine ⟨discPatch u w f,⋃ i, K i,discPatch_cont hu hw hf',hv,fun x hx => hoff x (hout x hx),
    pairApprox_patch hp hw hf' (fun x => hoff _ (hout _ (hj.avoid x))),
    MeasurableSet.iUnion fun i => (hk i).measurableSet,hm,?_⟩
  intro x hx j
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  simp only [pairAverage,Function.comp_apply,heq i x hi]
  exact (hl i x (hs i hi)).2.2 j

end
end PolydiscLean
