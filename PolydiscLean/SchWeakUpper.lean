import PolydiscLean.SchWeakPieces
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schWeak_upper (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
    ∀ {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ], (∀ᵐ w ∂μ, w ∈ polydisc d) →
    schWeak (schCellRatio μ) (r/2) ≠ ∞ →
    schWeak (schRatio μ) (r/2) ≤ L * schWeak (schCellRatio μ) (r/2) ∧
    ∀ {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ},
      schExtends hc T → ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)},
      SchSingularBasis T b → schWeakPower T b r ≤ L * schWeak (schCellRatio μ) (r/2) := by
  have hq : 0 < r/2 := by positivity
  obtain ⟨K,hK,h⟩ := schWeak_pieces d hq
  refine ⟨3^(r/2)*K,ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (by norm_num)) hK,?_⟩
  intro μ _ ho hf
  rw [mul_assoc]
  constructor
  · refine schWeak_scale hq ?_
    intro x hx hx' S hs
    obtain ⟨s,C,D,hm,ha,hb,he⟩ := h ho hf hx hx'
    exact (schWeak_window_merge hm ha hb hs).trans_eq he
  intro hc T he ι b hb
  refine schWeak_scale hq ?_
  intro x hx hx' S hs
  obtain ⟨s,C,D,hm,⟨_,κ,a,U,ha,hu,h₁⟩,⟨_,τ,c,V,hc',hv,h₂⟩,hh⟩ := h ho hf hx hx'
  rw [← hh]
  refine schWeak_merge h₁ h₂ hs ?_
  intro A B hA hB
  refine schWeak_rank_sum hb ha hc' ?_ hx hx' hs hA hB
  intro v
  rw [hu,hv,schIntegralPower,schIntegralPower,← lintegral_add_measure,
    Measure.restrict_add_restrict_compl hm,schLp_square]
  exact lintegral_congr_ae ((he.rep ho v).mono fun w hw => by simp only [hw])

end
end PolydiscLean
