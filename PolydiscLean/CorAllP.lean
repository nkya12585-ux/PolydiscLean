import PolydiscLean.PackCompLift
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem cor_allp (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d+1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d+1)) →
    ∀ {W : Torus m → Fin (d+1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    ∀ {T}, SchCompExtends W T → SchClass T r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy (d+1))}, SchSingularBasis T b →
    ∀ {p : ℝ}, 0 < p → AnalyticHardyCompact m (d+1) p Φ ∧
      analyticCompPower p Φ ≤ K * schSpectralPower T b r ^ (2/r) := by
  obtain ⟨_,D,_,hD,h⟩ := theorem_sch_comp (d+1) hr
  let q := r/2
  have hq : 0 < q := half_pos hr
  let C := packEmbeddingCost (d+1) (q+1)
  have hC : C ≠ ∞ := packEmbeddingCost_finite _ (by positivity)
  refine ⟨C*D^q⁻¹,ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by positivity) hD),?_⟩
  intro m Φ hd hΦ W σ hσ ht T he hc ι b hb p hp
  obtain ⟨hi,hu⟩ := h hd hΦ ht
  obtain ⟨_,_,_,hw⟩ := hu he hc hb
  obtain ⟨hk,hl⟩ := packComp_lift hd hΦ hσ ht hq (hi.mp ⟨T,he,hc⟩) hp
  rw [show 2/r = q⁻¹ by unfold q; rw [inv_div],mul_assoc]
  refine ⟨hk,hl.trans (mul_le_mul' le_rfl ?_)⟩
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow hw (by positivity)

end
end PolydiscLean
