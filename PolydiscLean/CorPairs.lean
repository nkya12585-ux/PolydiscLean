import PolydiscLean.SchPairUpper
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem cor_pairs {d m : ℕ} {p r ρ : ℝ} (hp : 2 ≤ p) (hr : 0 < r) (hρ : ρ < 1)
    {Φ : (Fin m → ℂ) → Fin (d+2) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d+2)))
    {W : Torus m → Fin (d+2) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
    (hf : ∀ᵐ u ∂torusMeasure m, TwoFaces ρ (W u)) :
    let μ := (torusMeasure m).map W
    ((analyticCompBounds p Φ).Nonempty ↔
      ∀ e : Fin 2 ↪ Fin (d+2), (⨆ R, dyadicRatio (coordMeasure μ e) R) ≠ ∞) ∧
    (AnalyticHardyCompact m (d+2) p Φ ↔
      ∀ e : Fin 2 ↪ Fin (d+2), Tendsto (dyadicRatio (coordMeasure μ e)) cofinite (𝓝 0)) ∧
    ((∃ T, SchCompExtends W T ∧ SchClass T r) ↔
      ∀ e : Fin 2 ↪ Fin (d+2), ∑' R, dyadicRatio (coordMeasure μ e) R ^ (r/2) ≠ ∞) := by
  classical
  intro μ
  obtain ⟨hb,hc⟩ := face_dyadic_iff hd hΦ hσ ht hρ hp hf
  refine ⟨hb,hc,?_⟩
  have hq : 0 < r/2 := by positivity
  obtain ⟨hw,_,hμ⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  have hfm := (ae_map_iff hw (measurableSet_twoFaces _ ρ)).mpr hf
  rw [schComp_iff hd hΦ ht hr]
  simp_rw [← schWindowSum_bidisc]
  constructor
  · exact fun h e => ne_top_of_le_ne_top h (schPair_lower μ hμ e hq)
  · intro h
    obtain ⟨K,hK,hu⟩ := schPair_upper d hρ hq
    let f := fun e : Fin 2 ↪ Fin (d+2) => schWindowSum (coordMeasure μ e) (r/2)
    have hs : ∑ e, f e ≠ ∞ := ENNReal.sum_ne_top.mpr (fun e _ => h e)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hs)
      (hu μ hfm _ fun e => Finset.single_le_sum (f := f) (fun _ _ => bot_le) (Finset.mem_univ e))

end
end PolydiscLean
