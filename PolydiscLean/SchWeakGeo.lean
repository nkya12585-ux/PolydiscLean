import PolydiscLean.SchWeakThreshold
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {α : Type} {f g : α → ℝ≥0∞} {p q : ℝ}

theorem schWeak_geo (hp : 0 < p) (hq : 0 < q) (hf : schWeak f q ≠ ∞)
    {x b : ℝ≥0∞} (hx : 0 < x) (hx' : x ≠ ∞) (hb : 0 < b) (hb' : b ≠ ∞)
    (k : ℕ) (h : ∀ i, g i ≠ 0 → ∃ n : ℕ, x * b^(n+k) < f i ∧ g i ≤ 2 * (x * b^(n+k))) :
    ∑' i, (g i)^p ≤ ((2:ℝ≥0∞)^p * (∑' n : ℕ, (b^(p-q))^(n+k))) * schWeak f q * x^(p-q) := by
  refine (schWeak_bands hp hq hf (fun n => x * b^(n+k)) (fun n => by positivity)
    (fun n => ENNReal.mul_ne_top hx' (ENNReal.pow_ne_top hb')) h).trans_eq ?_
  have he (n : ℕ) : (x*b^(n+k))^(p-q) = x^(p-q) * (b^(p-q))^(n+k) := by
    rw [ENNReal.mul_rpow_of_ne_top hx' (ENNReal.pow_ne_top hb'),
      ← ENNReal.rpow_natCast b,← ENNReal.rpow_mul,mul_comm ((n+k:ℕ):ℝ),
      ENNReal.rpow_mul,ENNReal.rpow_natCast]
  simp_rw [he,ENNReal.tsum_mul_left]
  ac_rfl

theorem schWeak_split (hq : 0 < q) :
    ∃ A B : ℝ≥0∞, A ≠ ∞ ∧ B ≠ ∞ ∧
    ∀ {α : Type} {f : α → ℝ≥0∞}, schWeak f q ≠ ∞ → (∀ i, f i ≠ ∞) →
    ∀ {x : ℝ≥0∞}, 0 < x → x ≠ ∞ →
    (∀ g : α → ℝ≥0∞, (∀ i, g i ≠ 0 → x < f i ∧ g i ≤ f i) →
      ∑' i, (g i)^(q/2) ≤ A * schWeak f q * x^(q/2-q)) ∧
    (∀ g : α → ℝ≥0∞, (∀ i, g i ≠ 0 → f i ≤ x ∧ g i ≤ f i) →
      ∑' i, (g i)^(2*q) ≤ B * schWeak f q * x^(2*q-q)) := by
  have h1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ≥0∞) < 2)
    (by linarith : q/2-q < 0)
  have h2 := ENNReal.rpow_lt_one (by norm_num : (2⁻¹:ℝ≥0∞) < 1) (by linarith : 0 < 2*q-q)
  refine ⟨(2:ℝ≥0∞)^(q/2) * (∑' n : ℕ, ((2:ℝ≥0∞)^(q/2-q))^(n+0)),
    (2:ℝ≥0∞)^(2*q) * (∑' n : ℕ, ((2⁻¹:ℝ≥0∞)^(2*q-q))^(n+1)),?_,?_,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
      (by simp only [Nat.add_zero,ENNReal.tsum_geometric]; exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h1).ne')
  · rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
      (ENNReal.mul_ne_top (ne_top_of_lt h2) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h2).ne'))
  intro α f hf ht x hx hx'
  constructor
  · intro g hg
    refine schWeak_geo (by positivity) hq hf hx hx' (by norm_num) (by norm_num) 0 ?_
    intro i hi
    obtain ⟨n,hn,hu⟩ := schWeak_high_band hx (ht i) (hg i hi).1
    exact ⟨n,hn,(hg i hi).2.trans hu⟩
  · intro g hg
    refine schWeak_geo (by positivity) hq hf hx hx' (by norm_num) (by norm_num) 1 ?_
    intro i hi
    obtain ⟨n,hn,hu⟩ := schWeak_low_band hx' ((pos_of_ne_zero hi).trans_le (hg i hi).2) (hg i hi).1
    exact ⟨n,hn,(hg i hi).2.trans hu⟩

end
end PolydiscLean

