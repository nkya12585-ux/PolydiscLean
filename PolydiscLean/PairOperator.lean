import PolydiscLean.OperatorCollar
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
set_option maxHeartbeats 1200000
variable {m d : ℕ} {p : ℝ} {Φ : (Fin m → ℂ) → Fin (d+2) → ℂ}
    {W : Torus m → Fin (d+2) → ℂ} {σ : ℕ → ℕ}
    (hp : 0 < p) (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d+2)))
    (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u)))
include hd hΦ ht

theorem pair_trace (e : Fin 2 ↪ Fin (d+2)) :
    DifferentiableOn ℂ (coordProj e ∘ Φ) (polydisc m) ∧
    MapsTo (coordProj e ∘ Φ) (polydisc m) (polydisc 2) ∧
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => (coordProj e ∘ Φ) (ray u (radii (σ n)).val))
      atTop (𝓝 ((coordProj e ∘ W) u))) ∧
    coordMeasure ((torusMeasure m).map W) e = (torusMeasure m).map (coordProj e ∘ W) := by
  have h : Differentiable ℂ (coordProj (α := ℂ) e) :=
    differentiable_pi.mpr fun i => differentiable_apply (e i)
  have hw := (trace_distribution hd.continuousOn
    (fun _ hz j => (hΦ hz j).le) ht).1
  exact ⟨h.comp_differentiableOn hd,fun _ hz i => hΦ hz (e i),
    ht.mono fun u hu => (h.continuous.tendsto _).comp hu,
    AEMeasurable.map_map_of_aemeasurable (coordProj_measurable e).aemeasurable hw⟩

include hp hσ
theorem face_operator_iff {ρ : ℝ} (hρ : ρ < 1)
    (hf : ∀ᵐ u ∂torusMeasure m, TwoFaces ρ (W u)) :
    ((analyticCompBounds p Φ).Nonempty ↔
      ∀ e : Fin 2 ↪ Fin (d+2), (analyticCompBounds p (coordProj e ∘ Φ)).Nonempty) ∧
    (AnalyticHardyCompact m (d+2) p Φ ↔
      ∀ e : Fin 2 ↪ Fin (d+2), AnalyticHardyCompact m 2 p (coordProj e ∘ Φ)) := by
  obtain ⟨hw,hprob,hμ⟩ := trace_distribution hd.continuousOn
    (fun _ hz j => (hΦ hz j).le) ht
  have hfm := (ae_map_iff hw (measurableSet_twoFaces _ ρ)).mpr hf
  have hfin : IsFiniteMeasure ((torusMeasure m).map W) :=
    ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  rw [analytic_bounded_collar_iff hp hd hΦ hσ ht, analytic_compact_collar_iff hp hd hΦ hσ ht,
    face_finite_iff hρ hp _ hμ hfm,face_zero_iff hρ hp _ hμ hfm]
  constructor <;> apply forall_congr' <;> intro e <;>
    obtain ⟨he,hm,ht',heq⟩ := pair_trace hd hΦ ht e
  · rw [heq,analytic_bounded_collar_iff hp he hm hσ ht']
  · rw [heq,analytic_compact_collar_iff hp he hm hσ ht']

omit hp in
theorem face_dyadic_iff {ρ : ℝ} (hρ : ρ < 1) (hp2 : 2 ≤ p)
    (hf : ∀ᵐ u ∂torusMeasure m, TwoFaces ρ (W u)) :
    let μ := (torusMeasure m).map W
    ((analyticCompBounds p Φ).Nonempty ↔
      ∀ e : Fin 2 ↪ Fin (d+2), (⨆ R, dyadicRatio (coordMeasure μ e) R) ≠ ∞) ∧
    (AnalyticHardyCompact m (d+2) p Φ ↔
      ∀ e : Fin 2 ↪ Fin (d+2), Tendsto (dyadicRatio (coordMeasure μ e)) cofinite (𝓝 0)) := by
  dsimp only
  obtain ⟨hb,hc⟩ := face_operator_iff (show 0 < p by linarith) hd hΦ hσ ht hρ hf
  obtain ⟨_,_,_,_,H⟩ := dyadic_operator_bounds hp2
  rw [hb,hc]
  constructor <;> apply forall_congr' <;> intro e <;>
    obtain ⟨he,hm,ht',heq⟩ := pair_trace hd hΦ ht e <;> rw [heq]
  · exact (H he hm hσ ht').2.2.1
  · exact (H he hm hσ ht').2.2.2

end
end PolydiscLean

