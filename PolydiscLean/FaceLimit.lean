import PolydiscLean.FaceReduction
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem coordMeasure_limit_le {d k : ℕ} (μ : Measure (Fin d → ℂ)) (e : Fin k ↪ Fin d)
    {p : ℝ} (hp : 0 < p) :
    collarPolynomialLimit (coordMeasure μ e) p ≤ collarPolynomialLimit μ p :=
  iInf_mono fun _ => coordMeasure_lower μ e hp _

theorem face_limit_upper (d : ℕ) {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Fin (d+2) → ℂ)) [IsFiniteMeasure μ],
      (∀ᵐ w ∂μ, w ∈ closedPolydisc (d+2)) → (∀ᵐ w ∂μ, TwoFaces ρ w) →
      ∀ B : ℝ≥0∞, (∀ e : Fin 2 ↪ Fin (d+2), collarPolynomialLimit (coordMeasure μ e) p ≤ B) →
      collarPolynomialLimit μ p ≤ K * B := by
  classical
  obtain ⟨K,hK,h⟩ := face_reduction d hρ hp
  refine ⟨K * (Fintype.card (Fin 2 ↪ Fin (d+2)) : ℝ≥0∞), by finiteness, ?_⟩
  intro μ _ hμ hf B hB
  have ht := tendsto_finsetSum (Finset.univ : Finset (Fin 2 ↪ Fin (d+2)))
    (fun e _ => polynomialCollarPower_limit (coordMeasure μ e) p)
  refine le_trans (le_of_tendsto_of_tendsto (polynomialCollarPower_limit μ p)
    (ENNReal.Tendsto.const_mul ht (Or.inr hK)) ?_) ?_
  · filter_upwards [(tendsto_order.mp radii_tendsto).1 ρ hρ] with n hn
    exact h μ hμ hf _ (.inr hn.le) _ fun e =>
      Finset.single_le_sum (f := fun c : Fin 2 ↪ Fin (d+2) => polynomialCollarPower (coordMeasure μ c) p (radii n).val) (fun _ _ => zero_le) (Finset.mem_univ e)
  · rw [mul_assoc]
    refine mul_le_mul' le_rfl ((Finset.sum_le_sum (fun e _ => hB e)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem face_finite_iff {d : ℕ} {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p)
    (μ : Measure (Fin (d+2) → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+2)) (hf : ∀ᵐ w ∂μ, TwoFaces ρ w) :
    polynomialCollarPower μ p (-1) ≠ ∞ ↔
      ∀ e : Fin 2 ↪ Fin (d+2), polynomialCollarPower (coordMeasure μ e) p (-1) ≠ ∞ := by
  classical
  refine ⟨fun h e => ne_top_of_le_ne_top h (coordMeasure_lower μ e hp _), fun h => ?_⟩
  obtain ⟨K,hK,hb⟩ := face_reduction d hρ hp
  let F := fun e : Fin 2 ↪ Fin (d+2) => polynomialCollarPower (coordMeasure μ e) p (-1)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (ENNReal.sum_ne_top.mpr (fun e _ => h e)))
    (hb μ hμ hf (-1) (.inl (by norm_num)) (∑ e, F e) fun e =>
      Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ e))

theorem face_zero_iff {d : ℕ} {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p)
    (μ : Measure (Fin (d+2) → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+2)) (hf : ∀ᵐ w ∂μ, TwoFaces ρ w) :
    collarPolynomialLimit μ p = 0 ↔
      ∀ e : Fin 2 ↪ Fin (d+2), collarPolynomialLimit (coordMeasure μ e) p = 0 := by
  refine ⟨fun h e => nonpos_iff_eq_zero.mp ((coordMeasure_limit_le μ e hp).trans_eq h), fun h => ?_⟩
  obtain ⟨K,_,hb⟩ := face_limit_upper d hρ hp
  exact nonpos_iff_eq_zero.mp ((hb μ hμ hf 0 (fun e => (h e).le)).trans_eq (mul_zero _))

end
end PolydiscLean

