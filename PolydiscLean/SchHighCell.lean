import PolydiscLean.SchHigh
import PolydiscLean.SchNormalized
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
  {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}

def schCut (d : ℕ) := schLower d / 4

theorem schCut_pos (d : ℕ) : 0 < schCut d :=
  ENNReal.div_pos (schLower_pos _).ne' (by norm_num)

theorem schCut_finite (d : ℕ) : schCut d ≠ ∞ := by unfold schCut schLower; finiteness

theorem schExtends.cell (he : schExtends hc T) (ht : IsCompactOperator T) (R : SchIndex d)
    (x : schHardy d) :
    ‖schRestrict μ R (T x)‖ₑ^2 = schIntegralPower (μ.restrict (schCell R)) x := by
  rw [schLp_square,schIntegralPower]
  apply lintegral_congr_ae
  filter_upwards [schRestrict_ae (T x) R,ae_restrict_of_ae
    (he.rep (schCompact_support he ht) x)] with z hz h
  simp only [hz,h]

theorem schTest_integral (R : SchIndex d) :
    schLower d * schCellRatio μ R ≤ schIntegralPower (μ.restrict (schCell R)) (schTest R) := by
  let V := ENNReal.ofReal (schVolume R)
  have h0 : V ≠ 0 := (ENNReal.ofReal_pos.mpr (schVolume_pos R)).ne'
  have ht : V ≠ ∞ := ENNReal.ofReal_ne_top
  have he : schLower d * schCellRatio μ R = ∫⁻ _ in schCell R, V⁻¹ * schLower d ∂μ := by
    rw [setLIntegral_const,schCellRatio,div_eq_mul_inv]
    unfold V
    ac_rfl
  rw [he,schIntegralPower]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with z hz
  refine (mul_le_mul' le_rfl (schTest_lower hz)).trans_eq ?_
  rw [← mul_assoc,ENNReal.inv_mul_cancel h0 ht,one_mul]

theorem schSquare_split {F : Type} [NormedAddCommGroup F] (x y : F) {a b : ℝ≥0∞}
    (h : a ≤ ‖x‖ₑ^2) (hl : ‖x-y‖ₑ^2 ≤ a/4) (hh : ‖y‖ₑ^2 ≤ b) :
    a/4 ≤ b := by
  refine le_trans ?_ hh
  have ha := ne_top_of_le_ne_top (show ‖x‖ₑ^2 ≠ ∞ by finiteness) h
  have h1 := ENNReal.toReal_mono (by finiteness) h
  have h2 := ENNReal.toReal_mono (by finiteness) hl
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_pow,toReal_eNorm,ENNReal.toReal_div,ENNReal.toReal_ofNat] at h1 h2 ⊢
  nlinarith [sq_nonneg (‖x-y‖ - ‖y‖),norm_le_norm_sub_add x y,
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2]

theorem schHigh_cell (he : schExtends hc T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {s : Finset ι} {t : ℝ≥0∞} (hs : ∀ i ∉ s, ‖T (b i)‖ₑ^2 ≤ schCut d * t)
    {R : SchIndex d} (hr : t < schCellRatio μ R) :
    schCut d ≤ ∑ i ∈ s, (schCellRatio μ R)⁻¹ *
      schIntegralPower (μ.restrict (schCell R)) (b i) := by
  let A := (schRestrict μ R).comp T
  let x := schTest R
  let y := schHigh b s x
  have ha : schLower d * schCellRatio μ R ≤ ‖A x‖ₑ^2 :=
    (schTest_integral R).trans_eq (he.cell ht R x).symm
  have hl : ‖A x - A y‖ₑ^2 ≤ schCut d * schCellRatio μ R := by
    rw [← map_sub]
    have hle : ‖A (x-y)‖ₑ^2 ≤ ‖T (x-y)‖ₑ^2 := by
      rw [← schRestrict_square (schCompact_support he ht) (T (x-y))]
      exact ENNReal.le_tsum (f := fun U => ‖schRestrict μ U (T (x-y))‖ₑ^2) R
    exact hle.trans ((hb.low_bound hs (schTest_norm R)).trans (mul_le_mul' le_rfl hr.le))
  have hh := schHigh_bound A b s (schTest_norm R)
  have hc' : schCut d * schCellRatio μ R = schLower d * schCellRatio μ R / 4 := by
    rw [schCut,div_eq_mul_inv,div_eq_mul_inv]
    ac_rfl
  rw [← mul_sum]
  have h := schSquare_split (A x) (A y) ha (hl.trans_eq hc') hh
  rw [← hc'] at h
  have h' := mul_le_mul' (le_refl (schCellRatio μ R)⁻¹) h
  rw [mul_left_comm,ENNReal.inv_mul_cancel (zero_le.trans_lt hr).ne' (schRatio_finite _),mul_one] at h'
  simpa only [A,ContinuousLinearMap.comp_apply,he.cell ht] using h'

end
end PolydiscLean
