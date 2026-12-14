import PolydiscLean.InteriorEmbedding
open MeasureTheory Finset Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def finiteTreeBound : ℝ≥0∞ := ENNReal.ofReal (2 * (fourierConstant + 1))

theorem finiteTreeBound_ne_top : finiteTreeBound ≠ ∞ := ENNReal.ofReal_ne_top

theorem tree_probability_embedding {D : ℕ} (K : ℕ) {t : ℝ} (ht : 0 < t)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ)) :
    ∀ᶠ B : ℕ in atTop,
      let μ := treeMeasure B K t c
      IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, ∃ i ∈ range (2^K), ∃ z : Torus2, w = treeTorus B K t i z ∧ w ∈ polydisc 2) ∧
      ∀ f : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ f (polydisc 2) →
        (∫⁻ w, ‖f w‖ₑ ^ (2 : ℝ) ∂μ) ≤ finiteTreeBound * polyHardy 2 f := by
  obtain ⟨L,hL⟩ := tree_cutoff_exists ht K
  filter_upwards [eventually_ge_atTop (2*D+2),eventually_gt_atTop (4*L)] with B hB hBL
  have hprob := treeMeasure_prob hB K t c hc hF
  have hs := treeMeasure_ae (K := K) (B := B) (by omega) ht c
  have hm : ∀ᵐ w ∂treeMeasure B K t c, w ∈ polydisc 2 := by
    filter_upwards [hs] with w hw
    obtain ⟨_,_,_,_,h⟩ := hw
    exact h
  refine ⟨hprob,hs,fun f hf => ?_⟩
  exact interior_embedding _ hm (by norm_num : (0:ℝ) < 2) finiteTreeBound_ne_top
    (treeMeasure_embedding hB hBL ht hL c hc hF) hf

end
end PolydiscLean
