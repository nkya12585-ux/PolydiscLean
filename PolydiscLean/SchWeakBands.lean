import PolydiscLean.SchWeakNecessary
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {α : Type} {f g : α → ℝ≥0∞} {p q : ℝ}

theorem schWeak_bands (hp : 0 < p) (hq : 0 < q) (hf : schWeak f q ≠ ∞)
    (a : ℕ → ℝ≥0∞) (ha : ∀ n, 0 < a n) (ha' : ∀ n, a n ≠ ∞)
    (h : ∀ i, g i ≠ 0 → ∃ n, a n < f i ∧ g i ≤ 2 * a n) :
    ∑' i, (g i)^p ≤ (2:ℝ≥0∞)^p * schWeak f q * ∑' n, (a n)^(p-q) := by
  classical
  let S := fun n => (schWeak_finite hq hf (ha n)).toFinset
  have hm (n i) : i ∈ S n ↔ a n < f i := Set.Finite.mem_toFinset _
  let F := fun n i => if i ∈ S n then (2*a n)^p else 0
  have hi (i) : (g i)^p ≤ ∑' n, F n i := by
    by_cases he : g i = 0
    · simp [he,ENNReal.zero_rpow_of_pos hp]
    obtain ⟨n,hn,hu⟩ := h i he
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => F n i) n)
    simp only [F,if_pos ((hm n i).mpr hn)]
    exact ENNReal.rpow_le_rpow hu hp.le
  refine (ENNReal.tsum_le_tsum hi).trans ?_
  rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [tsum_eq_sum (s := S n) (fun i hi => if_neg hi)]
  simp only [F,ite_true,Finset.sum_ite_mem,Finset.inter_self,sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul' (mul_le_mul' le_rfl (schWeak_bound q
    (S := S n) (fun i hi => (hm n i).mp hi))) le_rfl)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  have he : (a n)^p = (a n)^q * (a n)^(p-q) := by
    rw [← ENNReal.rpow_add _ _ (ha n).ne' (ha' n),show q+(p-q) = p by ring]
  rw [he]
  exact le_of_eq (by ac_rfl)

end
end PolydiscLean

