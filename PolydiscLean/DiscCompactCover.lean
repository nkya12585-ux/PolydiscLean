import PolydiscLean.DiscBumps
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem discCompactCover {X ι : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (U : ι → Set X) (hu : ∀ i, IsOpen (U i)) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ι → Set X, (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      μ.real ((⋃ i, U i) \ ⋃ i, K i) < ε := by
  classical
  let δ := ε / (Fintype.card ι + 1 : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hm : ∀ i, MeasurableSet (disjointed U i) :=
    by
      intro i
      rw [disjointed_apply, Finset.sup_eq_iSup]
      exact (hu i).measurableSet.diff (MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun _ => (hu j).measurableSet)
  choose K hs hk hb using fun i => (hm i).exists_isCompact_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨K,hk,fun i => (hs i).trans (disjointed_le U i),
    fun i j hij => (disjoint_disjointed U hij).mono (hs i) (hs j),?_⟩
  have hsub : ((⋃ i, U i) \ ⋃ i, K i) ⊆ ⋃ i, disjointed U i \ K i := by
    rintro x ⟨hx,hx'⟩
    rw [← iUnion_disjointed] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,hi,fun h => hx' (mem_iUnion.mpr ⟨i,h⟩)⟩
  refine lt_of_le_of_lt ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)) ?_
  refine lt_of_le_of_lt (sum_le_sum (g := fun _ => δ) fun i _ => ?_) ?_
  · simpa [measureReal_def,ENNReal.toReal_ofReal hd.le] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb i).le)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have h : δ * (Fintype.card ι + 1 : ℝ) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith

end
end PolydiscLean

