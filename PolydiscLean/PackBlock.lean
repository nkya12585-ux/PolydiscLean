import PolydiscLean.PackEntry
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem packBlock (R : SchIndex d) (k : Fin d → ℕ) (w : SchIndex d → ℝ≥0∞)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ u : SchOffset k, packEntry R (schAt k u) * w (schAt k u) ≤
      (338:ℝ≥0∞)^d * (schFactor (k-schLevel R))⁻¹ ^ q⁻¹ * (∑' S, w S ^ q)^q⁻¹ := by
  let E := fun u : SchOffset k => packEntry R (schAt k u)
  let W := fun u : SchOffset k => w (schAt k u)
  let C := (338:ℝ≥0∞)^d
  let D := (schFactor (k-schLevel R))⁻¹
  have hq' := zero_lt_one.trans_le hq
  have hh : ∑ u, E u * (W u)^q ≤ (C*D) * (∑' S, w S^q) := by
    have h : ∑ u, (W u)^q ≤ ∑' S, w S^q := by
      rw [schIndex_sum]
      exact ENNReal.le_tsum (f := fun n => ∑ v : SchOffset n, w (schAt n v)^q) k
    refine le_trans ?_ (mul_le_mul' le_rfl h)
    rw [mul_sum]
    exact sum_le_sum fun u _ => mul_le_mul' (packEntry_decay R (schAt k u)) le_rfl
  have hs := (schWeighted univ E W hq).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (packEntry_sum R k) (sub_nonneg.mpr hq)) hh)
  have ht := ENNReal.rpow_le_rpow hs (inv_nonneg.mpr hq'.le)
  rw [← ENNReal.rpow_mul,mul_inv_cancel₀ hq'.ne',ENNReal.rpow_one] at ht
  refine ht.trans_eq ?_
  change (C^(q-1)*(C*D*(∑' S, w S^q)))^q⁻¹ = _
  have he : C^(q-1)*C = C^q := by
    simpa using (ENNReal.rpow_add_of_nonneg (x := C) (q-1) 1 (by linarith) (by norm_num)).symm
  rw [← mul_assoc,← mul_assoc,he,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
    mul_inv_cancel₀ hq'.ne',ENNReal.rpow_one]

theorem packTilt_identity (n k : Fin d → ℕ) {q : ℝ} (hq : 0 < q) :
    schFactor k ^ (q⁻¹/2) * ((schFactor (k-n))⁻¹ ^ q⁻¹) =
    schFactor n ^ (q⁻¹/2) * schGap n k ^ (q⁻¹/2) := by
  have he : schFactor k * ((schFactor (k-n))⁻¹)^2 = schFactor n * schGap n k := by
    rw [← schGap_identity,← mul_assoc,← mul_assoc,ENNReal.mul_inv_cancel
      (schFactor_pos _).ne' (schFactor_finite _),one_mul]
  have h := congrArg (fun z : ℝ≥0∞ => z^(q⁻¹/2)) he
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ q⁻¹/2),
    schPower_two_mul,show 2*(q⁻¹/2) = q⁻¹ by ring] at h
  exact h

end
end PolydiscLean
