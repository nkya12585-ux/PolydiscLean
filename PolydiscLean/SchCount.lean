import PolydiscLean.SchHighCell
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def schFourth (d : ℕ) := schLargeBound d (1/(2*2)) 2

def schCountBound (d : ℕ) := schFourth d / (schCut d)^2

theorem schCountBound_finite (d : ℕ) : schCountBound d ≠ ∞ := by
  rw [schCountBound,div_eq_mul_inv]
  exact ENNReal.mul_ne_top (schLargeBound_finite _ (by norm_num) (by norm_num) (by norm_num))
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (schCut_pos _).ne'))

theorem schCount_algebra {d n m : ℕ}
    (h : ((n:ℝ≥0∞)*schCut d)^2 ≤ m * (schFourth d * n)) :
    (n:ℝ≥0∞) ≤ schCountBound d * m := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have hh : (n:ℝ≥0∞) * (schCut d)^2 ≤ schFourth d * m := by
    apply (ENNReal.mul_le_mul_iff_right hn' (by finiteness)).mp
    rw [mul_pow,sq (n:ℝ≥0∞)] at h
    convert h using 1 <;> ac_rfl
  rw [schCountBound,div_eq_mul_inv,mul_right_comm]
  have he := mul_le_mul' hh (le_refl ((schCut d)^2)⁻¹)
  rwa [mul_assoc,ENNReal.mul_inv_cancel (pow_ne_zero _ (schCut_pos d).ne')
    (ENNReal.pow_ne_top (schCut_finite d)),mul_one] at he

variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
  {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}

theorem schCount (he : schExtends hc T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {s : Finset ι} {t : ℝ≥0∞} (hs : ∀ i ∉ s, ‖T (b i)‖ₑ^2 ≤ schCut d * t)
    {S : Finset (SchIndex d)} (hS : ∀ R ∈ S, t < schCellRatio μ R) :
    (S.card:ℝ≥0∞) ≤ schCountBound d * s.card := by
  have hp (R) (hR : R ∈ S) : 0 < schCellRatio μ R := zero_le.trans_lt (hS R hR)
  let ν := schNormalized μ S
  haveI : IsFiniteMeasure ν := schNormalized_finite μ S hp
  let f := fun i => schIntegralPower ν (b i)
  have hh : (S.card:ℝ≥0∞) * schCut d ≤ ∑ i ∈ s, f i := by
    unfold f ν
    simp_rw [schNormalized_integral]
    rw [sum_comm]
    have h := sum_le_sum (s := (univ : Finset ↥S)) fun R _ =>
      schHigh_cell he ht hb hs (hS R R.property)
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using h
  have hu : ∑ i ∈ s, (f i)^2 ≤ schFourth d * S.card := by
    have h := schLarge_sum (schNormalized_open μ S) b (p := 1/(2*2)) (q := 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [schNormalized_sum μ S hp] at h
    simp only [ENNReal.rpow_two] at h
    exact (ENNReal.sum_le_tsum s).trans h
  apply schCount_algebra
  refine (pow_le_pow_left' hh 2).trans ?_
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow s f (by norm_num : (1:ℝ) ≤ 2)
  simp only [ENNReal.rpow_two,show (2:ℝ)-1 = 1 by norm_num,ENNReal.rpow_one] at h
  exact h.trans (mul_le_mul' le_rfl hu)

end
end PolydiscLean
