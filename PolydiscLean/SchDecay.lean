import PolydiscLean.SchGap
open Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schDisc_decay {n : ℕ} {z : ℂ} (hz : z ∈ discBand n) (k : ℕ) :
    ‖z‖^(2^k-1 : ℕ) ≤ 2 * ((2:ℝ)⁻¹)^(k-n) := by
  have ha := hz.1
  have hp := scaleWidth_pos n
  have hl : ‖z‖ < 1 := by linarith
  by_cases hk : k ≤ n
  · rw [Nat.sub_eq_zero_of_le hk,pow_zero,mul_one]
    exact (pow_le_one₀ (norm_nonneg _) hl.le).trans (by norm_num)
  have hh : (2:ℝ)^k * ‖z‖^(2^k-1 : ℕ) ≤ ∑ j ∈ range (2^k), ‖z‖^j := by
    have h := sum_le_sum (s := range (2^k)) (f := fun _ => ‖z‖^(2^k-1 : ℕ))
      (g := fun j => ‖z‖ ^ j) (fun j hj => pow_le_pow_of_le_one (norm_nonneg _) hl.le
        (show j ≤ 2^k-1 by have := mem_range.mp hj; omega))
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using h
  have hu : (∑ j ∈ range (2^k), ‖z‖^j) * (1-‖z‖) ≤ 1 := by
    rw [geom_sum_mul_of_le_one hl.le]
    exact sub_le_self _ (by positivity)
  have h := (mul_le_mul hh ha.le (by positivity) (sum_nonneg fun _ _ => by positivity)).trans hu
  have he : ((2:ℝ)⁻¹)^(k-n) = (2:ℝ)^n / 2^k := by
    rw [inv_pow,pow_sub₀ _ (by norm_num) (by omega),← div_eq_mul_inv,inv_div]
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [scaleWidth,inv_pow] at h
  field_simp at h
  linarith

variable {d : ℕ}
theorem schBin_decay {n : Fin d → ℕ} {u : SchOffset n} {w : Fin d → ℂ}
    (hw : w ∈ schCell (schAt n u)) (k : Fin d → ℕ) :
    ‖schMonomial (schBin k) w‖ₑ ≤ (2:ℝ≥0∞)^d * (schFactor (k-n))⁻¹ := by
  have hh := prod_le_prod₀ (s := univ) (fun j _ => pow_nonneg (norm_nonneg (w j))
    (schBin k j)) (fun j _ => schDisc_decay (schDiscBand (hw j)) (k j))
  rw [← ofReal_norm,schMonomial,norm_prod]
  simp_rw [norm_pow]
  refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
  simp only [schAt,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2^d),
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2⁻¹),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),schFactor,Pi.sub_apply,ENNReal.inv_pow]

end
end PolydiscLean
