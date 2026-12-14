import PolydiscLean.PairProjection
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def TwoFaces {d : ℕ} (ρ : ℝ) (w : Fin d → ℂ) : Prop :=
  ∀ e : Fin 3 ↪ Fin d, ∃ i, ‖w (e i)‖ ≤ ρ

theorem measurableSet_twoFaces (d : ℕ) (ρ : ℝ) :
    MeasurableSet {w : Fin d → ℂ | TwoFaces ρ w} := by
  classical
  simp only [TwoFaces,setOf_forall,setOf_exists]
  exact MeasurableSet.iInter fun e => MeasurableSet.iUnion fun i =>
    measurableSet_le (measurable_pi_apply (e i)).norm measurable_const

theorem face_reduction (d : ℕ) {ρ p : ℝ} (hρ : ρ < 1) (hp : 0 < p) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Fin (d+2) → ℂ)) [IsFiniteMeasure μ],
      (∀ᵐ w ∂μ, w ∈ closedPolydisc (d+2)) → (∀ᵐ w ∂μ, TwoFaces ρ w) →
      ∀ t : ℝ, t < 0 ∨ ρ ≤ t → ∀ B : ℝ≥0∞,
      (∀ e : Fin 2 ↪ Fin (d+2), polynomialCollarPower (coordMeasure μ e) p t ≤ B) →
      polynomialCollarPower μ p t ≤ K * B := by
  classical
  induction d with
  | zero =>
    refine ⟨1,by simp,?_⟩
    intro μ _ _ _ t _ B h
    have hi := h (Function.Embedding.refl (Fin 2))
    change polynomialCollarPower (μ.map id) p t ≤ B at hi
    simpa using hi
  | succ d ih =>
    obtain ⟨K,hK,ih⟩ := ih
    refine ⟨ENNReal.ofReal (16/(1-ρ)) * ((d+3 : ℕ) * K), by finiteness,?_⟩
    intro μ _ hμ hf t ht B hB
    have hs : ∀ᵐ w ∂μ, ∃ j, ‖w j‖ ≤ ρ := by
      filter_upwards [hf] with w hw
      let e : Fin 3 ↪ Fin (d+3) := Fin.castLEEmb (by omega)
      obtain ⟨i,hi⟩ := hw e
      exact ⟨e i,hi⟩
    refine (faceDelete_upper (d := d+2) μ hμ hp hρ ht hs).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hj (j : Fin (d+3)) :
        polynomialCollarPower (μ.map (faceDelete j)) p t ≤ K * B := by
      have hfj : ∀ᵐ w ∂μ.map (faceDelete j), TwoFaces ρ w := by
        apply (ae_map_iff (faceDelete_measurable j).aemeasurable
          (measurableSet_twoFaces _ ρ)).mpr
        exact hf.mono fun w hw e => hw (e.trans j.succAboveEmb)
      refine ih _ (faceDelete_ae μ j hμ) hfj t ht B fun e => ?_
      unfold coordMeasure
      rw [Measure.map_map (coordProj_measurable e) (faceDelete_measurable j)]
      exact hB (e.trans j.succAboveEmb)
    refine (Finset.sum_le_sum (fun j _ => hj j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end PolydiscLean
