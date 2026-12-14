import PolydiscLean.SchWeakRank
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι κ τ : Type} {T : E →L[ℂ] F} {U : E →L[ℂ] G} {V : E →L[ℂ] H}
  {b : HilbertBasis ι ℂ E} {a : HilbertBasis κ ℂ E} {c : HilbertBasis τ ℂ E}

theorem schWeak_low (hb : SchSingularBasis T b) {S : Finset ι} {x : ℝ≥0∞}
    (hs : ∀ i ∉ S, ‖T (b i)‖ₑ^2 ≤ x) (v : E) (hv : ∀ i ∈ S, ⟪b i,v⟫_ℂ = 0) :
    ‖T v‖ₑ^2 ≤ ‖v‖ₑ^2 * x := by
  rw [← hb.diagonal,← schParseval b v,← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ S
  · simp [hv i hi]
  exact mul_le_mul' le_rfl (hs i hi)

theorem schWeak_rank_sum (hb : SchSingularBasis T b) (ha : SchSingularBasis U a)
    (hc : SchSingularBasis V c) (he : ∀ v, ‖T v‖ₑ^2 = ‖U v‖ₑ^2 + ‖V v‖ₑ^2)
    {x : ℝ≥0∞} (hx : 0 < x) (hx' : x ≠ ∞)
    {S : Finset ι} {A : Finset κ} {B : Finset τ} (hs : ∀ i ∈ S, 3*x < ‖T (b i)‖ₑ^2)
    (hu : ∀ i ∉ A, ‖U (a i)‖ₑ^2 ≤ x) (hw : ∀ i ∉ B, ‖V (c i)‖ₑ^2 ≤ x) :
    S.card ≤ A.card + B.card := by
  refine schWeak_rank b a c S A B ?_
  intro v hv hv₁ hv₂
  have hl : ‖v‖ₑ^2 * (3*x) ≤ ‖T v‖ₑ^2 := by
    rw [← hb.diagonal,← schParseval b v,← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : i ∈ S
    · exact mul_le_mul' le_rfl (hs i hi).le
    simp [hv i hi]
  rw [he] at hl
  have h := hl.trans (add_le_add (schWeak_low ha hu v hv₁) (schWeak_low hc hw v hv₂))
  by_contra hn
  rw [← two_mul] at h
  have hz : ‖v‖ₑ^2 * x ≠ 0 := mul_ne_zero (pow_ne_zero _ (by simpa using hn)) hx.ne'
  have ht : ‖v‖ₑ^2 * x ≠ ∞ := ENNReal.mul_ne_top (by finiteness) hx'
  have hh : (3:ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.mul_le_mul_iff_left hz ht).mp
    convert h using 1 <;> ac_rfl
  norm_num at hh

end
end PolydiscLean
