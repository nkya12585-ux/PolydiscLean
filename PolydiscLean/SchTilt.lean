import PolydiscLean.SchGap
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schTilt (p : ℝ) (n k : Fin d → ℕ) := schGap n k ^ p

theorem schTilt_pos (p : ℝ) (n k : Fin d → ℕ) : 0 < schTilt p n k :=
  ENNReal.rpow_pos (schGap_pos _ _) (schGap_finite _ _)

theorem schTilt_finite {p : ℝ} (hp : 0 < p) (n k : Fin d → ℕ) : schTilt p n k ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg hp.le (schGap_finite _ _)

theorem schTilt_cauchy {p : ℝ} (hp : 0 < p) (n : Fin d → ℕ) (f : (Fin d → ℕ) → ℝ≥0∞) :
    (∑' k, f k)^2 ≤ schGapBound d p * ∑' k, (schTilt p n k)⁻¹ * (f k)^2 := by
  let w := schTilt p n
  have he (k) : w k * (w k)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (schTilt_pos _ _ _).ne' (schTilt_finite hp _ _)
  have h1 (k) : w k * ((w k)⁻¹ * f k) = f k := by rw [← mul_assoc,he,one_mul]
  have h2 (k) : w k * ((w k)⁻¹ * f k)^2 = (w k)⁻¹ * (f k)^2 := by
    rw [mul_pow,← mul_assoc,sq,← mul_assoc,he,one_mul]
  have h := schWeighted_tsum w (fun k => (w k)⁻¹ * f k) (by norm_num : (1:ℝ) ≤ 2)
  simp_rw [h1,ENNReal.rpow_two,h2,show (2:ℝ)-1 = 1 by norm_num,ENNReal.rpow_one] at h
  exact h.trans (mul_le_mul' (schGap_sum n hp) le_rfl)

theorem schTilt_cancel {p : ℝ} (hp : 0 < p) (n k : Fin d → ℕ) (a b : ℝ≥0∞) :
    schTilt p n k * a * ((schTilt p n k)⁻¹ ^ 2 * b) = (schTilt p n k)⁻¹ * (b * a) := by
  rw [sq]
  have he := ENNReal.mul_inv_cancel (schTilt_pos p n k).ne' (schTilt_finite hp n k)
  calc
    _ = (schTilt p n k * (schTilt p n k)⁻¹) * ((schTilt p n k)⁻¹ * (b*a)) := by ac_rfl
    _ = _ := by rw [he,one_mul]

theorem schTilt_trace {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (n k : Fin d → ℕ) :
    schGap n k * (schTilt p n k * ((schTilt p n k)⁻¹ ^ 2) ^ q) =
      schGap n k ^ (1 + p - 2*p*q) := by
  have h0 := (schGap_pos n k).ne'
  have ht := schGap_finite n k
  rw [schTilt,← ENNReal.inv_rpow,← ENNReal.rpow_two,← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul,ENNReal.inv_rpow,← ENNReal.rpow_neg,← ENNReal.rpow_add _ _ h0 ht]
  conv_lhs => lhs; rw [← ENNReal.rpow_one (schGap n k)]
  rw [← ENNReal.rpow_add _ _ h0 ht]
  congr 1
  ring

end
end PolydiscLean
