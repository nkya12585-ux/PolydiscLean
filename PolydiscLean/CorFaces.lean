import PolydiscLean.PairOperator
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 1600000 in
theorem cor_faces {d : ℕ} {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d+2) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d+2)) →
    ∀ {W : Torus m → Fin (d+2) → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    (∀ᵐ u ∂torusMeasure m, TwoFaces ρ (W u)) →
    ((analyticCompBounds p Φ).Nonempty ↔
      ∀ e : Fin 2 ↪ Fin (d+2), (analyticCompBounds p (coordProj e ∘ Φ)).Nonempty) ∧
    (AnalyticHardyCompact m (d+2) p Φ ↔
      ∀ e : Fin 2 ↪ Fin (d+2), AnalyticHardyCompact m 2 p (coordProj e ∘ Φ)) ∧
    ((analyticCompBounds p Φ).Nonempty →
      let E := analyticHardyEssentialPower p Φ ^ (1/p)
      let B := ⨆ e : Fin 2 ↪ Fin (d+2), analyticHardyEssentialPower p (coordProj e ∘ Φ) ^ (1/p)
      E ≤ K * B ∧ B ≤ L * E) := by
  obtain ⟨_,_,U,V,_,_,hU,hV,H⟩ := tail_power_uniform (d := d+1) hp
  obtain ⟨_,_,X,Y,_,_,hX,hY,G⟩ := tail_power_uniform (d := 1) hp
  obtain ⟨D,hD,F⟩ := face_limit_upper d hρ hp
  have hr : 0 < 1/p := by positivity
  refine ⟨(U*D*Y)^(1/p),(X*V)^(1/p), ENNReal.rpow_ne_top_of_nonneg hr.le (by finiteness),
    ENNReal.rpow_ne_top_of_nonneg hr.le (by finiteness),?_⟩
  intro m Φ hd hΦ W σ hσ ht hf
  obtain ⟨hb,hc⟩ := face_operator_iff hp hd hΦ hσ ht hρ hf
  refine ⟨hb,hc,?_⟩
  intro h E B
  let μ := (torusMeasure m).map W
  obtain ⟨hw,hprob,hμ⟩ := trace_distribution hd.continuousOn
    (fun _ hz j => (hΦ hz j).le) ht
  have hfm := (ae_map_iff hw (measurableSet_twoFaces _ ρ)).mpr hf
  have hfin : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  let A := fun e : Fin 2 ↪ Fin (d+2) => analyticHardyEssentialPower p (coordProj e ∘ Φ)
  have hg (e : Fin 2 ↪ Fin (d+2)) :
      A e ≤ X * collarPolynomialLimit (coordMeasure μ e) p ∧
      collarPolynomialLimit (coordMeasure μ e) p ≤ Y * A e := by
    obtain ⟨he,hm,ht',heq⟩ := pair_trace hd hΦ ht e
    unfold μ
    rw [heq]
    exact (G he hm hσ ht' (hb.mp h e)).2.2
  obtain ⟨hu,hv⟩ := (H hd hΦ hσ ht h).2.2
  have h₁ : analyticHardyEssentialPower p Φ ≤ U*D*Y * (⨆ e, A e) := by
    rw [mul_assoc,mul_assoc]
    exact hu.trans (mul_le_mul' le_rfl (F μ hμ hfm _ fun e =>
      (hg e).2.trans (mul_le_mul' le_rfl (le_iSup A e))))
  have h₂ : (⨆ e, A e) ≤ X*V * analyticHardyEssentialPower p Φ := by
    rw [mul_assoc]
    exact iSup_le fun e => (hg e).1.trans
      (mul_le_mul' le_rfl ((coordMeasure_limit_le μ e hp).trans hv))
  have h₃ := ENNReal.rpow_le_rpow h₁ hr.le
  have h₄ := ENNReal.rpow_le_rpow h₂ hr.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.iSup_rpow_of_pos hr A] at h₃ h₄
  exact ⟨h₃,h₄⟩

end
end PolydiscLean
