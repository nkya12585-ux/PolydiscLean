import PolydiscLean.ShiftPrefix
open MeasureTheory Set Filter Finset
namespace PolydiscLean
noncomputable section
namespace PhaseProfile
variable (P : PhaseProfile)

def partialWeight (B K i k : ℕ) (z : Torus2) := ∏ j ∈ Finset.range k, P.pathValue B K i j z

theorem partialWeight_cont (B K i k : ℕ) : Continuous (P.partialWeight B K i k) := by
  refine continuous_finsetProd _ fun j _ => P.cont.comp ?_
  exact ((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd)

theorem partialWeight_bound (B K i k : ℕ) (z : Torus2) :
    |P.partialWeight B K i k z| ≤ (2:ℝ)^k := by
  unfold partialWeight
  rw [Finset.abs_prod]
  refine le_trans (b := ∏ _ ∈ Finset.range k, (2:ℝ))
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_) (by simp)
  intro j _
  unfold pathValue
  rw [abs_of_nonneg (P.bounds _).1]
  exact (P.bounds _).2

theorem partialWeight_uniform (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B K i : ℕ, ∀ z w : Torus2,
      dist (pathPrefix B K i k z) (pathPrefix B K i k w) < δ →
      |P.partialWeight B K i k z - P.partialWeight B K i k w| < ε := by
  let G := fun x : Torus k => ∏ j, P.F (x j)
  have hg : Continuous G :=
    continuous_finsetProd _ fun j _ => P.cont.comp (continuous_apply j)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) ε he
  refine ⟨δ,hδ,fun B K i z w hx => ?_⟩
  have h' := h hx
  rw [Real.dist_eq] at h'
  unfold partialWeight
  rw [← Fin.prod_univ_eq_prod_range,← Fin.prod_univ_eq_prod_range]
  exact h'

end PhaseProfile
end
end PolydiscLean
