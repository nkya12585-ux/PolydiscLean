import PolydiscLean.SchPairLower
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schPair_upper (d : ℕ) {ρ q : ℝ} (hρ : ρ < 1) (hq : 0 < q) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Fin (d+2) → ℂ)),
    (∀ᵐ w ∂μ, TwoFaces ρ w) → ∀ B : ℝ≥0∞,
    (∀ e : Fin 2 ↪ Fin (d+2), schWindowSum (coordMeasure μ e) q ≤ B) →
    schWindowSum μ q ≤ K * B := by
  induction d with
  | zero =>
    refine ⟨1,by simp,?_⟩
    intro μ _ B h
    have hi := h (Function.Embedding.refl (Fin 2))
    change schWindowSum (μ.map id) q ≤ B at hi
    simpa using hi
  | succ d ih =>
    obtain ⟨K,hK,ih⟩ := ih
    obtain ⟨L,hL,hl⟩ := schDelete_sum (d+2) hρ hq
    refine ⟨L*K,ENNReal.mul_ne_top hL hK,?_⟩
    intro μ hf B hB
    have hs : ∀ᵐ w ∂μ, ∃ j, ‖w j‖ ≤ ρ := by
      filter_upwards [hf] with w hw
      let e : Fin 3 ↪ Fin (d+3) := Fin.castLEEmb (by omega)
      obtain ⟨i,hi⟩ := hw e
      exact ⟨e i,hi⟩
    rw [mul_assoc]
    refine hl μ hs _ ?_
    intro j
    have hfj : ∀ᵐ w ∂μ.map (faceDelete j), TwoFaces ρ w := by
      apply (ae_map_iff (faceDelete_measurable j).aemeasurable
        (measurableSet_twoFaces _ ρ)).mpr
      exact hf.mono fun w hw e => hw (e.trans j.succAboveEmb)
    refine ih _ hfj _ fun e => ?_
    unfold coordMeasure
    rw [Measure.map_map (coordProj_measurable e) (faceDelete_measurable j)]
    exact hB (e.trans j.succAboveEmb)

end
end PolydiscLean
