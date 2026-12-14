import PolydiscLean.PairGoodLocal
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

structure PairStrip (J : Set Torus2) : Prop where
  meas : MeasurableSet J
  pos : 0 < haar2.real J
  edge : haar2.real (J \ interior J) = 0
  avoid : ∀ y, (0,y) ∉ J

theorem strip_sdiff (A B C : Set Torus2) :
    haar2.real (A \ C) ≤ haar2.real (A \ B) + haar2.real (B \ C) := by
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro x ⟨hx,hc⟩
  by_cases h : x ∈ B
  · exact Or.inr ⟨h,hc⟩
  · exact Or.inl ⟨hx,h⟩

theorem PairStrip.inner {J : Set Torus2} (hj : PairStrip J) {ε : ℝ} (he : 0 < ε) :
    ∃ S, IsCompact S ∧ S ⊆ interior J ∧ haar2.real (J \ S) < ε := by
  obtain ⟨S,hs,hc,hm⟩ := isOpen_interior.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top haar2 (interior J)) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨S,hc,hs,(strip_sdiff J (interior J) S).trans_lt ?_⟩
  rw [hj.edge,zero_add]
  simpa [measureReal_def,ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hm

theorem PairStrip.selection {ι : Type} [Fintype ι] {u : Torus2 → DiscPoint}
    {F : ι → DiscPoint → ℝ} {b : ι → ℝ} {R : ℝ}
    (hu : Continuous u) (hf : ∀ i, Continuous (F i)) {J : Set Torus2} (hj : PairStrip J)
    (h : ∀ x ∈ J, ∃ f, DiscTrial R (u x) f ∧ ∀ i, discMean (F i) f < b i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (K U : Fin n → Set Torus2) (f : Fin n → ℂ → DiscPoint),
      (∀ i, IsCompact (K i)) ∧ (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, DiscPoly (f i)) ∧ (∀ i, ∀ x ∈ U i, x ∈ J ∧ pairGood u F b R x (f i)) ∧
      haar2.real (J \ ⋃ i, K i) < ε := by
  obtain ⟨S,hs,hs',hm⟩ := hj.inner (half_pos he)
  have hh (x) (hx : x ∈ S) : ∃ (U : Set Torus2) (f : ℂ → DiscPoint),
      x ∈ U ∧ IsOpen U ∧ DiscPoly f ∧ ∀ z ∈ U, z ∈ J ∧ pairGood u F b R z f := by
    obtain ⟨f,hf',hb⟩ := h x (interior_subset (hs' hx))
    obtain ⟨U,hx',ho,hU⟩ := pairGood_local hu hf (hs' hx) hf' hb
    exact ⟨U,f,hx',ho,hf'.1,hU⟩
  obtain ⟨n,K,U,f,hk,ho,hsub,hd,hp,hl,hm'⟩ := discSelection haar2 hs hh (half_pos he)
  exact ⟨n,K,U,f,hk,ho,hsub,hd,hp,hl,(strip_sdiff J S _).trans_lt (by linarith)⟩

end
end PolydiscLean
