import PolydiscLean.SchWeakLevel
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def SchWeakPiece {d : ℕ} (μ : Measure (Fin d → ℂ)) (x : ℝ≥0∞) (q : ℝ) (C : ℝ≥0∞) :=
  SchWeakLevel (schRatio μ) x q C ∧
  ∃ (ι : Type) (b : HilbertBasis ι ℂ (schHardy d)) (T : schHardy d →L[ℂ] Lp ℂ 2 μ),
    SchSingularBasis T b ∧ (∀ v, ‖T v‖ₑ^2 = schIntegralPower μ v) ∧
    SchWeakLevel (fun i => ‖T (b i)‖ₑ^2) x q C

theorem schWeak_piece (d : ℕ) {p : ℝ} (hp : 0 < p) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
    ∀ {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ], (∀ᵐ w ∂μ, w ∈ polydisc d) →
    ∀ {x C : ℝ≥0∞} {q : ℝ}, 0 < x → x ≠ ∞ → C ≠ ∞ →
    schCellSum μ p ≤ C * x^(p-q) → SchWeakPiece μ x q (L*C) := by
  obtain ⟨K,hK,h⟩ := sch_window_comparison d hp
  let L := K + schPowerBound d p
  have hL : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hK,schPowerBound_finite d hp⟩
  refine ⟨L,hL,?_⟩
  intro μ _ ho x C q hx hx' hC hs
  have hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d := ho.mono fun w hw j => (hw j).le
  have hw : schWindowSum μ p ≤ L*C*x^(p-q) := by
    rw [mul_assoc]
    exact (h μ ho).2.trans (mul_le_mul' (le_add_of_nonneg_right bot_le) hs)
  have ht := ENNReal.mul_ne_top hL hC
  obtain ⟨T,he,hT,ι,b,hb,_⟩ := schSufficient hc hp
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ht (ENNReal.rpow_ne_top_of_ne_zero hx.ne' hx')) hw)
  refine ⟨schWeak_level hp hx hx' ht hw,ι,b,T,hb,?_,schWeak_level hp hx hx' ht ?_⟩
  · intro v
    rw [schLp_square,schIntegralPower]
    exact lintegral_congr_ae ((he.rep ho v).mono fun w hw => by simp only [hw])
  · simp_rw [schPower_two_mul]
    rw [mul_assoc]
    exact (schUpper he hT hb hp).trans (mul_le_mul' (le_add_of_nonneg_left bot_le) hs)

end
end PolydiscLean
