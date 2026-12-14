import PolydiscLean.SchWeakCut
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schWeak_count {α : Type} {f : α → ℝ≥0∞} {p q : ℝ} (hp : 0 < p)
    {x C : ℝ≥0∞} (hx : 0 < x) (hx' : x ≠ ∞)
    (h : ∑' i, f i ^ p ≤ C * x^(p-q)) {S : Finset α} (hs : ∀ i ∈ S, x < f i) :
    x^q * S.card ≤ C := by
  have hu : x^p * S.card ≤ C * x^(p-q) := by
    refine le_trans ?_ ((ENNReal.sum_le_tsum S).trans h)
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => ENNReal.rpow_le_rpow (hs i hi).le hp.le
  refine (ENNReal.mul_le_mul_iff_left (show x^(p-q) ≠ 0 from (ENNReal.rpow_pos hx hx').ne')
    (ENNReal.rpow_ne_top_of_ne_zero hx.ne' hx')).mp ?_
  rw [mul_right_comm,← ENNReal.rpow_add _ _ hx.ne' hx',show q+(p-q) = p by ring]
  exact hu

end
end PolydiscLean
