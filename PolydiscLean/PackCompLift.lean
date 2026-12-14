import PolydiscLean.PackWeakLift
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d m : ℕ}

theorem packComp_lift {Φ : (Fin m → ℂ) → Fin (d+1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d+1)))
    {W : Torus m → Fin (d+1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    {q : ℝ} (hq : 0 < q) (hf : schWindowSum ((torusMeasure m).map W) q ≠ ∞)
    {p : ℝ} (hp : 0 < p) :
    AnalyticHardyCompact m (d+1) p Φ ∧
    analyticCompPower p Φ ≤ packEmbeddingCost (d+1) (q+1) * schWindowSum ((torusMeasure m).map W) q ^ q⁻¹ := by
  let μ := (torusMeasure m).map W
  have hh : schWindowSum μ (q+1) ≤ schWindowSum μ q ^ (1+q⁻¹) := packLift _ hq
  have ht' := ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hf) hh
  obtain ⟨hc,he⟩ := packComp hd hΦ hσ ht (show 1 ≤ q+1 by linarith) ht' hp
  refine ⟨hc,he.trans (mul_le_mul' le_rfl ?_)⟩
  have h := ENNReal.rpow_le_rpow hh (show 0 ≤ (q+1)⁻¹ by positivity)
  rwa [← ENNReal.rpow_mul,show (1+q⁻¹)*(q+1)⁻¹ = q⁻¹ by field_simp] at h

end
end PolydiscLean
