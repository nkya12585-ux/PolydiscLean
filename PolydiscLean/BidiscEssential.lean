import PolydiscLean.LemmaRect
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem windowLimit_le_dyadicTail {p : ℝ} (hp : 2 ≤ p) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) →
      collarWindowLimit μ p ≤ K * dyadicTail μ := by
  obtain ⟨C,hC,H⟩ := window_le_rectanglePower hp
  refine ⟨(C+1)*4*36,by finiteness,fun μ hμ => ?_⟩
  obtain ⟨_,h,_,h'⟩ := rectangleTail_bounds μ
  have hW : collarWindowLimit μ p ≤ (C+1) * collarRectangleLimit μ := by
    unfold collarRectangleLimit
    rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
    exact iInf_mono fun n => (H _ (ae_restrict_of_ae hμ) 1).trans (mul_le_mul' le_self_add le_rfl)
  exact hW.trans ((mul_le_mul' le_rfl (h'.trans (mul_le_mul' le_rfl h))).trans_eq (by ac_rfl))

theorem eq_essential {p : ℝ} (hp : 2 ≤ p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin 2 → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc 2) →
    ∀ {W : Torus m → Fin 2 → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    (analyticCompBounds p Φ).Nonempty →
    let μ := (torusMeasure m).map W
    let E := analyticHardyEssentialPower p Φ
    E ≤ K * dyadicC0Distance μ ∧ dyadicC0Distance μ ≤ L * E ∧
    Tendsto (dyadicAreaPower μ) (𝓝[>] 0) (𝓝 (dyadicC0Distance μ)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A,B,U,V,ha,hb,hu,hv,H⟩ := tail_power_uniform (d := 1) hp0
  obtain ⟨C,hC,HC⟩ := windowLimit_le_dyadicTail hp
  obtain ⟨D,hD,HD⟩ := dyadic_tail_le_window_limit hp0
  refine ⟨U*B*C,D*A*V,by finiteness,by finiteness,?_⟩
  intro m Φ hd hΦ W σ hσ ht hcomp μ E
  obtain ⟨hprob,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have hfinite : IsFiniteMeasure μ := ⟨hprob.measure_univ.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H hd hΦ hσ ht hcomp
  rw [dyadicC0Distance_eq]
  refine ⟨?_,?_,dyadicAreaPower_limit μ⟩
  · rw [mul_assoc,mul_assoc]
    exact h₃.trans (mul_le_mul' le_rfl (h₂.trans (mul_le_mul' le_rfl (HC μ hμ))))
  · rw [mul_assoc,mul_assoc]
    exact (HD μ hμ).trans (mul_le_mul' le_rfl (h₁.trans (mul_le_mul' le_rfl h₄)))

theorem dyadic_compact_windows {p : ℝ} (hp : 2 ≤ p) (μ : Measure (Fin 2 → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc 2) :
    Tendsto (oneCoordinateTestPowerConstantTotal μ p) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (dyadicRatio μ) cofinite (𝓝 0) := by
  obtain ⟨K,L,hK,hL,H⟩ := lemma_rect hp
  rw [← dyadicTail_zero_iff]
  constructor
  · intro h
    have hu : Tendsto (fun t => L * oneCoordinateTestPowerConstantTotal μ p t)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h (Or.inr hL)
    apply le_antisymm _ zero_le
    apply ge_of_tendsto hu
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (rectangleTail_bounds μ).1.trans ((iInf_le
      (fun s : Ioi (0:ℝ) => rectanglePower μ s.val) ⟨t,ht⟩).trans (H μ hμ t).2)
  · intro h
    have hr : rectangleTail μ = 0 := le_antisymm
      ((rectangleTail_bounds μ).2.1.trans (by rw [h,mul_zero])) zero_le
    have ht : Tendsto (rectanglePower μ) (𝓝[>] 0) (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨s,hs⟩ := iInf_lt_iff.mp (show rectangleTail μ < ε by rwa [hr])
      have he : ∀ᶠ t in (𝓝[>] (0:ℝ)), t < s.val :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show 0 < s.val from s.property))
      exact he.mono fun t hts => (rectanglePower_mono μ hts.le).trans hs.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul ht (Or.inr hK))
      (fun _ => zero_le) (fun s => (H μ hμ s).1)

theorem dyadic_operator_bounds {p : ℝ} (hp : 2 ≤ p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin 2 → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc 2) →
    ∀ {W : Torus m → Fin 2 → ℂ} {σ : ℕ → ℕ}, Tendsto σ atTop atTop →
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    let μ := (torusMeasure m).map W
    let A := ⨆ R, dyadicRatio μ R
    analyticCompPower p Φ ≤ K * A ∧ A ≤ L * analyticCompPower p Φ ∧
    ((analyticCompBounds p Φ).Nonempty ↔ A ≠ ∞) ∧
    (AnalyticHardyCompact m 2 p Φ ↔ Tendsto (dyadicRatio μ) cofinite (𝓝 0)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K,L,hK,hL,H⟩ := analyticCompPower_uniform (d := 1) hp0
  obtain ⟨C,D,hC,hD,HR⟩ := lemma_rect hp
  refine ⟨K*C*36,D*L,by finiteness,by finiteness,?_⟩
  intro m Φ hd hΦ W σ hσ ht μ A
  obtain ⟨_,hμ,_⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  obtain ⟨ha,hb,hc⟩ := H hd hΦ hσ ht
  obtain ⟨h₁,h₂⟩ := HR μ hμ 1
  obtain ⟨h₃,h₄⟩ := dyadic_bounded_comparison μ
  have h₅ : A ≤ D*L*analyticCompPower p Φ := by
    rw [mul_assoc]
    exact h₃.trans (h₂.trans (mul_le_mul' le_rfl hc))
  refine ⟨?_,h₅,?_,(oneCoordinate_analytic_compact_iff hp0 hd hΦ hσ ht).trans
    (dyadic_compact_windows hp μ hμ)⟩
  · rw [mul_assoc,mul_assoc]
    exact hb.trans (mul_le_mul' le_rfl (h₁.trans (mul_le_mul' le_rfl h₄)))
  · constructor
    · rintro ⟨M,hM⟩
      have hf : analyticCompPower p Φ ≠ ∞ :=
        ne_top_of_le_ne_top hM.1 (iInf_le (fun c : analyticCompBounds p Φ => c.val) ⟨M,hM⟩)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hD hL) hf) h₅
    · intro hf
      exact ⟨_,ha (ne_top_of_le_ne_top (ENNReal.mul_ne_top hC
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hf) h₄)) h₁)⟩

end
end PolydiscLean
