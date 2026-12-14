import PolydiscLean.PackWeight
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

theorem packSmall (R : SchIndex d) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ Ω : Set (Torus d), MeasurableSet Ω →
      torusMeasure d Ω ≤ ENNReal.ofReal δ → ¬ (schCell R ∩ openTent Ω).Nonempty := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set (Torus d)).Nonempty)
    (packP_cont R).continuousOn
  have h0 := packP_pos R x
  let C := (50*338:ℝ)^d
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < 1/(C * packP R x) by positivity))]
    with δ hδ hδ'
  intro Ω hΩ hμ he
  obtain ⟨w,hw,hu⟩ := he
  have hl : 1 ≤ C * packAvg (packIndicator Ω) R := openTent_cell hΩ hw hu
  have hm : packAvg (packIndicator Ω) R ≤ δ * packP R x := by
    have ha : packAvg (packIndicator Ω) R = ∫ y in Ω, packP R y ∂torusMeasure d := by
      rw [← integral_indicator hΩ]
      exact integral_congr_ae (ae_of_all _ fun y => by by_cases hy : y ∈ Ω <;> simp [packIndicator,hy])
    rw [ha]
    refine (integral_mono (pack_cont_integrable (packP_cont R)).integrableOn
      (integrable_const (packP R x)) (fun y => hx (mem_univ y))).trans ?_
    rw [setIntegral_const,smul_eq_mul,Measure.real]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ
    rw [ENNReal.toReal_ofReal (show 0 ≤ δ from le_of_lt hδ)] at hh
    exact mul_le_mul_of_nonneg_right hh h0.le
  have hf := hl.trans (mul_le_mul_of_nonneg_left hm hc.le)
  rw [mul_left_comm] at hf
  exact (lt_div_iff₀ (mul_pos hc h0) |>.mp hδ').not_ge hf

def packSup (μ : Measure (Fin d → ℂ)) (δ : ℝ) (R : SchIndex d) :=
  ⨆ Ω : Set (Torus d), ⨆ _ : MeasurableSet Ω, ⨆ _ : torusMeasure d Ω ≤ ENNReal.ofReal δ,
    packWeight μ Ω R

theorem packSup_zero (μ : Measure (Fin d → ℂ)) {q : ℝ} (hq : 0 < q)
    (hf : schCellSum μ q ≠ ∞) :
    Tendsto (fun δ => ∑' R, packSup μ δ R ^ q) (𝓝[>] 0) (𝓝 0) := by
  refine pack_tail_zero (fun R => schCellRatio μ R ^ q) hf _ ?_ ?_
  · intro δ R
    exact ENNReal.rpow_le_rpow (iSup_le fun Ω => iSup_le fun _ => iSup_le fun _ =>
      packWeight_le μ Ω R) hq.le
  · intro R
    filter_upwards [packSmall R] with δ hδ
    have h : packSup μ δ R = 0 := by
      refine le_bot_iff.mp (iSup_le fun Ω => iSup_le fun hΩ => iSup_le fun hμ => ?_)
      simp [packWeight,hδ Ω hΩ hμ]
    rw [h,ENNReal.zero_rpow_of_pos hq]

end
end PolydiscLean

