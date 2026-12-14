import PolydiscLean.DiscPatchBumps
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

theorem discSelection {X Y : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [Measure.InnerRegularCompactLTTop μ] {S : Set X} (hs : IsCompact S)
    {P : X → Y → Prop} {Q : Y → Prop}
    (h : ∀ x ∈ S, ∃ (U : Set X) (y : Y), x ∈ U ∧ IsOpen U ∧ Q y ∧ ∀ u ∈ U, P u y)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : ℕ) (K U : Fin n → Set X) (f : Fin n → Y),
      (∀ i, IsCompact (K i)) ∧ (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, Q (f i)) ∧ (∀ i, ∀ x ∈ U i, P x (f i)) ∧
      μ.real (S \ ⋃ i, K i) < ε := by
  classical
  choose U y hx hu hq hp using fun x : S => h x x.property
  obtain ⟨s,hs'⟩ := hs.elim_finite_subcover U hu fun x hx' =>
    mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩
  let e := (Fintype.equivFin s).symm
  let V := fun i => U (e i).val
  have hv (i) : IsOpen (V i) := hu _
  obtain ⟨K,hk,hsub,hd,hm⟩ := discCompactCover μ V hv he
  refine ⟨_,K,V,fun i => y (e i).val,hk,hv,hsub,hd,fun _ => hq _,fun _ => hp _,
    lt_of_le_of_lt (measureReal_mono (show (S \ ⋃ i, K i) ⊆ ((⋃ i, V i) \ ⋃ i, K i) from
      fun x hx => ⟨(show S ⊆ ⋃ i, V i from ?_) hx.1,hx.2⟩)) hm⟩
  intro x hxs
  obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp (hs' hxs)
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  exact mem_iUnion.mpr ⟨j,by simpa [V,hj] using hh⟩

end
end PolydiscLean
