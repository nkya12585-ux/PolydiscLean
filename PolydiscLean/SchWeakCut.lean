import PolydiscLean.SchWeakStrong
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {d : ℕ} {μ : Measure (Fin d → ℂ)}

theorem schWeak_cut (μ : Measure (Fin d → ℂ)) (x : ℝ≥0∞) :
    ∃ s : Set (Fin d → ℂ), MeasurableSet s ∧
    (∀ i, schCellRatio (μ.restrict s) i ≠ 0 →
      x < schCellRatio μ i ∧ schCellRatio (μ.restrict s) i ≤ schCellRatio μ i) ∧
    (∀ i, schCellRatio (μ.restrict sᶜ) i ≠ 0 →
      schCellRatio μ i ≤ x ∧ schCellRatio (μ.restrict sᶜ) i ≤ schCellRatio μ i) := by
  let s := ⋃ i : {i // x < schCellRatio μ i}, schCell i.val
  have hh (i : SchIndex d) {w} (hw : w ∈ schCell i) : w ∈ s ↔ x < schCellRatio μ i := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      rw [schCell_unique hw hj]
      exact j.property
    · intro h
      exact mem_iUnion.mpr ⟨⟨i,h⟩,hw⟩
  have hl (t : Set (Fin d → ℂ)) (i : SchIndex d) :
      schCellRatio (μ.restrict t) i ≤ schCellRatio μ i :=
    ENNReal.div_le_div_right (Measure.restrict_le_self _) _
  have hn (t : Set (Fin d → ℂ)) (i : SchIndex d)
      (h : schCellRatio (μ.restrict t) i ≠ 0) : (schCell i ∩ t).Nonempty := by
    by_contra he
    apply h
    rw [schCellRatio,Measure.restrict_apply (measurableSet_schCell i),
      not_nonempty_iff_eq_empty.mp he,measure_empty,ENNReal.zero_div]
  refine ⟨s,MeasurableSet.iUnion (fun i => measurableSet_schCell _),?_,?_⟩
  · intro i h
    obtain ⟨w,hw,hs⟩ := hn s i h
    exact ⟨(hh i hw).mp hs,hl _ i⟩
  · intro i h
    obtain ⟨w,hw,hs⟩ := hn sᶜ i h
    exact ⟨le_of_not_gt (mt (hh i hw).mpr hs),hl _ i⟩

theorem schWeak_restrict {s : Set (Fin d → ℂ)} (hs : MeasurableSet s) (μ : Measure (Fin d → ℂ))
    (R : SchIndex d) :
    schRatio μ R = schRatio (μ.restrict s) R + schRatio (μ.restrict sᶜ) R := by
  simp only [schRatio,← ENNReal.add_div,← Measure.add_apply,Measure.restrict_add_restrict_compl hs]

end
end PolydiscLean

