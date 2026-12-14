import PolydiscLean.SchChunk
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schCell_open {R : SchIndex d} {w : Fin d → ℂ} (hw : w ∈ schCell R) :
    w ∈ polydisc d := by rw [← schCell_partition]; exact Set.mem_iUnion.mpr ⟨R,hw⟩

theorem schMonomial_le {z : Fin d → ℂ} (hz : z ∈ polydisc d) (a : Fin d → ℕ) :
    ‖schMonomial a z‖ ≤ 1 := by
  rw [schMonomial,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hz j).le

theorem schChunk_trace {ι : Type} (b : HilbertBasis ι ℂ (schHardy d))
    {n : Fin d → ℕ} {u : SchOffset n} {w : Fin d → ℂ}
    (hw : w ∈ schCell (schAt n u)) (k : Fin d → ℕ) :
    (∑' i, ‖schChunk k (b i) w‖ₑ ^ 2) ≤
      schFactor k * ((2:ℝ≥0∞)^d * (schFactor (k-n))⁻¹)^2 := by
  simp_rw [← schChunk_inner,schParseval',schChunkKernel_norm]
  have hc : ((schOffsetFinset k).card : ℝ≥0∞) = schFactor k := by
    rw [schOffsetFinset,card_map,card_univ,schOffset_card]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => pow_le_pow_left' ?_ _
  have he : schMonomial (schBin k + a) w = schMonomial (schBin k) w * schMonomial a w := by
    simp only [schMonomial,Pi.add_apply,pow_add,prod_mul_distrib]
  rw [he,← ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),ofReal_norm]
  refine (mul_le_of_le_one_right zero_le ?_).trans (schBin_decay hw k)
  exact (ENNReal.ofReal_le_ofReal (schMonomial_le (schCell_open hw) a)).trans_eq ENNReal.ofReal_one

def schEnergy (μ : Measure (Fin d → ℂ)) (R : SchIndex d) (k : Fin d → ℕ) (x : schHardy d) :=
  (∫⁻ w in schCell R, ‖schChunk k x w‖ₑ ^ 2 ∂μ) / schCellRatio μ R

theorem schRatio_finite (R : SchIndex d) : schCellRatio μ R ≠ ∞ := by
  rw [schCellRatio,div_eq_mul_inv]
  exact ENNReal.mul_ne_top (measure_ne_top _ _)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (schVolume_pos _)).ne')

theorem schCell_mass (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :
    μ (schCell R) = ENNReal.ofReal (schVolume R) * schCellRatio μ R :=
  (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (schVolume_pos R)).ne'
    ENNReal.ofReal_ne_top).symm

theorem schEnergy_eq (R : SchIndex d) (k : Fin d → ℕ) (x : schHardy d) :
    schCellRatio μ R * schEnergy μ R k x =
      ∫⁻ w in schCell R, ‖schChunk k x w‖ₑ ^ 2 ∂μ := by
  by_cases h : schCellRatio μ R = 0
  · have hz := schCell_mass μ R
    rw [h,mul_zero] at hz
    rw [h,zero_mul,Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure]
  exact ENNReal.mul_div_cancel h (schRatio_finite R)

theorem schNormed_avg (R : SchIndex d) (f : (Fin d → ℂ) → ℝ≥0∞)
    {B : ℝ≥0∞} (h : ∀ w ∈ schCell R, f w ≤ B) :
    (∫⁻ w in schCell R, f w ∂μ) / schCellRatio μ R ≤ ENNReal.ofReal (schVolume R) * B := by
  have hh : (∫⁻ w in schCell R, f w ∂μ) ≤ ∫⁻ _ in schCell R, B ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_schCell R)] with w hw using h w hw
  refine (ENNReal.div_le_div_right hh _).trans ?_
  rw [setLIntegral_const,schCell_mass μ R,mul_comm B, mul_right_comm,div_eq_mul_inv,mul_assoc]
  apply mul_le_of_le_one_right zero_le
  by_cases hz : schCellRatio μ R = 0
  · simp [hz]
  rw [ENNReal.mul_inv_cancel hz (schRatio_finite R)]

theorem schEnergy_trace {ι : Type} (b : HilbertBasis ι ℂ (schHardy d))
    (n : Fin d → ℕ) (u : SchOffset n) (k : Fin d → ℕ) :
    ∑' i, schEnergy μ (schAt n u) k (b i) ≤ ((2:ℝ≥0∞)^d)^2 * schGap n k := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  unfold schEnergy
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,← lintegral_finsetSum _ (fun i _ =>
    (schChunk_continuous k (b i)).measurable.eNorm.pow_const _)]
  refine (schNormed_avg _ _ (fun w hw => (ENNReal.sum_le_tsum s).trans
    (schChunk_trace b hw k))).trans_eq ?_
  rw [schVolume_level,mul_pow,← schGap_identity n k]
  ac_rfl

end
end PolydiscLean
