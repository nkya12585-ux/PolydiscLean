import PolydiscLean.CorAllP
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem cor_weakall (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d+1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d+1)) →
    ∀ {W : Torus m → Fin (d+1) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    ∀ {T}, SchCompExtends W T → SchWeakClass T r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy (d+1))}, SchSingularBasis T b →
    ∀ {p : ℝ}, 0 < p → AnalyticHardyCompact m (d+1) p Φ ∧
      analyticCompPower p Φ ≤ K * schWeakPower T b r ^ (2/r) := by
  obtain ⟨_,D,_,hD,h⟩ := cor_weak_comp (d+1) hr
  let q := r/2
  have hq : 0 < q := half_pos hr
  obtain ⟨B,hB,hbnd⟩ := packWeak_lift hq
  let C := packEmbeddingCost (d+1) (2*q+1)
  have hC : C ≠ ∞ := packEmbeddingCost_finite _ (by positivity)
  refine ⟨C*(B*(D^2))^((2*q)⁻¹),ENNReal.mul_ne_top hC (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top hD))),?_⟩
  intro m Φ hd hΦ W σ hσ ht T he hc ι b hb p hp
  obtain ⟨hi,hu⟩ := h hd hΦ ht
  obtain ⟨_,_,_,hw⟩ := hu he hc hb
  have hf := hi.mp ⟨T,he,hc⟩
  have hq' : 0 < 2*q := by positivity
  obtain ⟨hk,hl⟩ := packComp_lift hd hΦ hσ ht hq' (schWeak_window_strong hq hf) hp
  have hx := (hbnd hf).trans (mul_le_mul' le_rfl (pow_le_pow_left' hw 2))
  rw [mul_pow,← mul_assoc] at hx
  have hh := ENNReal.rpow_le_rpow hx (inv_nonneg.mpr hq'.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),schPower_two_mul,
    show 2*(2*q)⁻¹ = 2/r by unfold q; field_simp] at hh
  rw [mul_assoc]
  exact ⟨hk,hl.trans (mul_le_mul' le_rfl hh)⟩

end
end PolydiscLean
