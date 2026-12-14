import PolydiscLean.DyadicTail
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def dyadicC0Distance (μ : Measure (Fin 2 → ℂ)) : ℝ≥0∞ :=
  ⨅ f : {f : DyadicRectangle → ℂ // Tendsto f cofinite (𝓝 0)},
    ⨆ R, ‖((dyadicRatio μ R).toReal : ℂ) - f.val R‖ₑ

theorem dyadicRatio_enorm (μ : Measure (Fin 2 → ℂ)) [IsFiniteMeasure μ]
    (R : DyadicRectangle) :
    ‖((dyadicRatio μ R).toReal : ℂ)‖ₑ = dyadicRatio μ R := by
  have hf : dyadicRatio μ R ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr (dyadicArea_pos R)).ne'
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hf]

theorem dyadicC0Distance_eq (μ : Measure (Fin 2 → ℂ)) [IsFiniteMeasure μ] :
    dyadicC0Distance μ = dyadicTail μ := by
  classical
  let a := fun R => ((dyadicRatio μ R).toReal : ℂ)
  apply le_antisymm
  · refine le_iInf fun s => ?_
    let f := fun R => if s.val < dyadicArea R then a R else 0
    have hf : Tendsto f cofinite (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      have he : ∀ᶠ R : DyadicRectangle in cofinite, ¬ s.val < dyadicArea R := by
        change {R : DyadicRectangle | ¬ ¬ s.val < dyadicArea R}.Finite
        simpa only [not_not] using finite_dyadic_large (show 0 < s.val from s.property)
      exact he.mono fun R hR => (if_neg hR).symm
    unfold dyadicC0Distance
    refine iInf_le_of_le ⟨f,hf⟩ (iSup_le fun R => ?_)
    change ‖a R - f R‖ₑ ≤ dyadicAreaPower μ s.val
    by_cases h : s.val < dyadicArea R
    · simp [f,h]
    · rw [show f R = 0 from if_neg h, sub_zero, show ‖a R‖ₑ = _ from dyadicRatio_enorm μ R]
      exact le_iSup_of_le R (le_iSup_of_le (not_lt.mp h) le_rfl)
  · refine le_iInf fun f => ?_
    let D := ⨆ R, ‖a R - f.val R‖ₑ
    have h : Tendsto (fun R => ‖f.val R‖ₑ) cofinite (𝓝 0) := by
      simpa only [enorm_zero] using f.property.enorm
    have ht : Tendsto (fun ε : ℝ≥0∞ => D + ε) (𝓝[>] 0) (𝓝 D) := by
      have hε : Tendsto (fun ε : ℝ≥0∞ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [add_zero] using (tendsto_const_nhds (x := D)).add hε
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨s,hs⟩ := dyadic_small_of_cofinite (ENNReal.tendsto_nhds_zero.mp h ε hε)
    refine (iInf_le (fun t : Ioi (0:ℝ) => dyadicAreaPower μ t.val) s).trans
      (iSup_le fun R => iSup_le fun hR => ?_)
    rw [← dyadicRatio_enorm μ R]
    have he : ‖a R‖ₑ ≤ ‖a R - f.val R‖ₑ + ‖f.val R‖ₑ := by
      simpa only [sub_add_cancel] using eNorm_add_le (a R - f.val R) (f.val R)
    exact he.trans (add_le_add (le_iSup (fun R => ‖a R - f.val R‖ₑ) R) (hs R hR))

end
end PolydiscLean
