import PolydiscLean.CorPairs
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 1600000 in
theorem cor_pairs_estimate (d : ℕ) {ρ r : ℝ} (hρ : ρ < 1) (hr : 0 < r) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d+2) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d+2)) →
    ∀ {W : Torus m → Fin (d+2) → ℂ} {σ : ℕ → ℕ},
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) →
    (∀ᵐ u ∂torusMeasure m, TwoFaces ρ (W u)) →
    ∀ {T}, SchCompExtends W T → SchClass T r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy (d+2))}, SchSingularBasis T b →
    ∀ U : (Fin 2 ↪ Fin (d+2)) → (schHardy 2 →L[ℂ] schHardyBoundary m),
    (∀ e, SchCompExtends (coordProj e ∘ W) (U e)) →
    ∀ {κ : (Fin 2 ↪ Fin (d+2)) → Type} (a : ∀ e, HilbertBasis (κ e) ℂ (schHardy 2)),
    (∀ e, SchSingularBasis (U e) (a e)) →
    (∀ e, SchClass (U e) r) ∧
    schSpectralPower T b r ≤ K * ∑ e, schSpectralPower (U e) (a e) r ∧
    (∑ e, schSpectralPower (U e) (a e) r) ≤ L * schSpectralPower T b r := by
  classical
  have hq : 0 < r/2 := by positivity
  obtain ⟨C,D,hC,hD,h⟩ := theorem_sch_comp (d+2) hr
  obtain ⟨A,B,hA,hB,g⟩ := theorem_sch_comp 2 hr
  obtain ⟨P,hP,hp⟩ := schPair_upper d hρ hq
  refine ⟨C*P*B,Fintype.card (Fin 2 ↪ Fin (d+2)) * (A*D),by finiteness,by finiteness,?_⟩
  intro m Φ hd hΦ W σ ht hf T he hc ι b hb U hu κ a ha
  let μ := (torusMeasure m).map W
  obtain ⟨hw,_,hμ⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  have hfm := (ae_map_iff hw (measurableSet_twoFaces _ ρ)).mpr hf
  obtain ⟨h₀,h₁⟩ := h hd hΦ ht
  obtain ⟨_,h₂,h₃,h₄⟩ := h₁ he hc hb
  let f := fun e => schSpectralPower (U e) (a e) r
  have H (e : Fin 2 ↪ Fin (d+2)) : SchClass (U e) r ∧
      f e ≤ A * schWindowSum (coordMeasure μ e) (r/2) ∧
      schWindowSum (coordMeasure μ e) (r/2) ≤ B * f e := by
    obtain ⟨he',hm,ht',heq⟩ := pair_trace hd hΦ ht e
    have hl := ne_top_of_le_ne_top (h₀.mp ⟨T,he,hc⟩) (schPair_lower μ hμ e hq)
    unfold μ at hl ⊢
    rw [heq] at hl ⊢
    obtain ⟨V,hV,hv⟩ := (g he' hm ht').1.mpr hl
    have hvu : V = U e := by
      apply schBasis_ext
      intro i
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [hV i,hu e i] with x hx hy
      exact hx.trans hy.symm
    subst V
    obtain ⟨_,ha',hb',hc'⟩ := (g he' hm ht').2 (hu e) hv (ha e)
    exact ⟨hv,ha'.trans (mul_le_mul' le_rfl hb'),hc'⟩
  refine ⟨fun e => (H e).1,?_,?_⟩
  · rw [mul_assoc,mul_assoc]
    refine h₂.trans (mul_le_mul' le_rfl (h₃.trans (hp μ hfm _ fun e => ?_)))
    exact (H e).2.2.trans (mul_le_mul' le_rfl (single_le_sum (f := f) (fun _ _ => bot_le) (mem_univ e)))
  · have hl (e) : f e ≤ A * D * schSpectralPower T b r := by
      rw [mul_assoc]
      exact (H e).2.1.trans (mul_le_mul' le_rfl ((schPair_lower μ hμ e hq).trans h₄))
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc,f] using
      sum_le_sum (s := univ) (fun e _ => hl e)

end
end PolydiscLean

