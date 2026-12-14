import PolydiscLean.SchDiagonal
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem schHilbertCell (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :
    (2:ℝ≥0∞)⁻¹ ^ d * schCellRatio μ R ≤ ∫⁻ w in schCell R, schDiagonal w ∂μ ∧
    (∫⁻ w in schCell R, schDiagonal w ∂μ) ≤ (2:ℝ≥0∞)^d * schCellRatio μ R := by
  let V := ENNReal.ofReal (schVolume R)
  have h0 : V ≠ 0 := (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne'
  have ht : V ≠ ∞ := ENNReal.ofReal_ne_top
  have hi (c : ℝ≥0∞) : c * schCellRatio μ R =
      ∫⁻ _ in schCell R, V⁻¹ * c ∂μ := by
    rw [setLIntegral_const,schCellRatio,div_eq_mul_inv]
    unfold V
    ac_rfl
  rw [hi,hi]
  have he (w : Fin d → ℂ) : V⁻¹ * (V * schDiagonal w) = schDiagonal w := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel h0 ht,one_mul]
  constructor
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with w hw
    exact (mul_le_mul' le_rfl (schDiagonal_cell hw).1).trans_eq (he w)
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with w hw
    exact (he w).symm.trans_le (mul_le_mul' le_rfl (schDiagonal_cell hw).2)

theorem schHilbert_interior (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d) :
    (2:ℝ≥0∞)⁻¹ ^ d * schCellSum μ 1 ≤ schHilbertSum μ ∧
    schHilbertSum μ ≤ (2:ℝ≥0∞)^d * schCellSum μ 1 := by
  rw [schHilbertSum_eq,schCell_integral μ hμ,schCellSum]
  simp_rw [ENNReal.rpow_one,← ENNReal.tsum_mul_left]
  exact ⟨ENNReal.tsum_le_tsum fun R => (schHilbertCell μ R).1,
    ENNReal.tsum_le_tsum fun R => (schHilbertCell μ R).2⟩

theorem schHilbert_support (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    (hs : schHilbertSum μ ≠ ∞) : ∀ᵐ w ∂μ, w ∈ polydisc d := by
  have he (j : Fin d) : μ (schFace j) = 0 := by
    let e := fun n : ℕ => fun k : Fin d => if k = j then n else 0
    have hi : Function.Injective e := by
      intro a b h
      simpa [e] using congrFun h j
    have hm (n : ℕ) : μ (schFace j) ≤ ∫⁻ w, ‖schMonomial (e n) w‖ₑ ^ 2 ∂μ := by
      have h : MeasurableSet (schFace j) :=
        (measurableSet_polydiscCore d 1).inter
          (measurableSet_eq_fun (measurable_pi_apply j).norm measurable_const)
      rw [← lintegral_indicator_one h]
      refine lintegral_mono fun w => ?_
      by_cases hw : w ∈ schFace j
      · rw [indicator_of_mem hw,schMonomial,Finset.prod_eq_single j]
        · rw [← ofReal_norm,norm_pow,hw.2,one_pow,ENNReal.ofReal_one,one_pow]
          exact le_rfl
        · intro k _ hk
          simp [e,hk]
        · simp
      · rw [indicator_of_notMem hw]
        exact zero_le
    have hh : (∑' _ : ℕ, μ (schFace j)) ≤ schHilbertSum μ :=
      (ENNReal.tsum_le_tsum hm).trans (tsum_comp_le_tsum_of_injective hi
        (fun a => ∫⁻ w, ‖schMonomial a w‖ₑ ^ 2 ∂μ))
    by_contra hn
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hn] at hh
    exact hs (top_unique hh)
  have h (j : Fin d) : ∀ᵐ w ∂μ, w ∉ schFace j := by simpa [ae_iff] using he j
  filter_upwards [hμ,ae_all_iff.mpr h] with w hw hh
  exact fun j => lt_of_le_of_ne (hw j) fun he => hh j ⟨hw,he⟩

theorem schHilbert_iff (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) :
    schHilbertSum μ ≠ ∞ ↔ schWindowSum μ 1 ≠ ∞ := by
  rw [sch_sum_iff zero_lt_one μ hμ]
  constructor
  · intro h
    have hs := schHilbert_support μ hμ h
    refine ⟨hs,?_⟩
    have hh := ne_top_of_le_ne_top h (schHilbert_interior μ hs).1
    intro ht
    rw [ht,ENNReal.mul_top (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))] at hh
    exact hh rfl
  · rintro ⟨hs,h⟩
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) h) (schHilbert_interior μ hs).2

end
end PolydiscLean

