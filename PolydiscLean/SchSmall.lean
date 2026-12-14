import PolydiscLean.SchMoved
open MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
  {hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}

theorem schSubadd_tsum {ι : Type*} (f : ι → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) :
    (∑' i, f i) ^ q ≤ ∑' i, f i ^ q := by
  rw [ENNReal.tsum_eq_iSup_sum,ENNReal.iSup_rpow_of_pos hq]
  exact iSup_le fun s => (sch_subadditive s f hq hl).trans (ENNReal.sum_le_tsum s)

theorem schExtends.rep (he : schExtends hμ T) (ho : ∀ᵐ w ∂μ, w ∈ polydisc d) :
    SchRepresents T schKernel := by
  apply schRepresents_of_basis
  intro a
  filter_upwards [ho,(schMonomial_mem hμ a).coeFn_toLp] with w hw h
  rw [he a,schColumn,h,schKernel_basis hw]

theorem schCell_gram (he : schExtends hμ T) (ht : IsCompactOperator T) (R : SchIndex d) :
    let S := (schRestrict μ R).comp T
    S.comp (adjoint S) = (schMovedOp μ R).comp (adjoint (schMovedOp μ R)) := by
  intro S
  have hs : SchRepresents S schKernel := by
    intro x
    filter_upwards [schRestrict_ae (T x) R,ae_restrict_of_ae
      (he.rep (schCompact_support he ht) x)] with w hw h
    exact hw.trans h
  apply hs.gram (schMoved_rep μ R)
  filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with w hw
  filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with z hz
  exact (schMoved_inner hz hw).symm

theorem schSmall_upper (he : schExtends hμ T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) :
    schSpectralPower T b (2*q) ≤ schLocalBound d q * schCellSum μ q := by
  have hc (R : SchIndex d) : IsCompactOperator ((schRestrict μ R).comp T) :=
    ht.clm_comp (schRestrict μ R)
  choose J c h using fun R => schSingularBasis_exists _ (hc R)
  refine (schCell_glue ht (schCompact_support he ht) hb hq hl c).trans ?_
  rw [schCellSum,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun R => ?_
  have hm : IsCompactOperator (schMovedOp μ R) := schSynthesis_compact _
  refine (schGram_bound (schCell_gram he ht R) (hc R) hm (h R) (schHardyBasis d) hq hl).trans ?_
  simp only [schSpectralPower,schHardyBasis_eq,schMoved_basis]
  exact schMoved_power μ R hq

theorem schSmall_exists (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1) (hs : schWindowSum μ q ≠ ∞) :
    ∃ T, schExtends hc T ∧ SchClass T (2*q) := by
  have h1 : schWindowSum μ 1 ≠ ∞ := by
    have hh := ne_top_of_le_ne_top hs (schSubadd_tsum (schRatio μ) hq hl)
    simp only [schWindowSum,ENNReal.rpow_one]
    intro h
    rw [h,ENNReal.top_rpow_of_pos hq] at hh
    exact hh rfl
  obtain ⟨T,he,ht,_⟩ := (schHS_exists hc).mpr h1
  obtain ⟨ι,b,hb⟩ := schSingularBasis_exists T ht
  exact ⟨T,he,ht,ι,b,hb,ne_top_of_le_ne_top (ENNReal.mul_ne_top (schLocalBound_finite d hq)
    (ne_top_of_le_ne_top hs (schCellSum_le μ hq))) (schSmall_upper he ht hb hq hl)⟩

end
end PolydiscLean
