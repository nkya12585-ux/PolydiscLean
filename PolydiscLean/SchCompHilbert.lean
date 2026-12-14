import PolydiscLean.SchHilbert
import PolydiscLean.BoundaryPullback
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {m d : ℕ}

theorem schMonomial_diff (a : Fin d → ℕ) : Differentiable ℂ (schMonomial a) := by
  unfold schMonomial
  fun_prop

def schCompHilbertSum (Φ : (Fin m → ℂ) → Fin d → ℂ) :=
  ∑' a : Fin d → ℕ, polyHardy 2 (schMonomial a ∘ Φ)

theorem schCompHilbert {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    let μ := (torusMeasure m).map W
    schCompHilbertSum Φ = schHilbertSum μ ∧
    (schCompHilbertSum Φ ≠ ∞ ↔ schWindowSum μ 1 ≠ ∞) ∧
    (schCompHilbertSum Φ ≠ ∞ →
      (∀ᵐ w ∂μ, w ∈ polydisc d) ∧
      (2:ℝ≥0∞)⁻¹ ^ d * schCellSum μ 1 ≤ schCompHilbertSum Φ ∧
      schCompHilbertSum Φ ≤ (2:ℝ≥0∞)^d * schCellSum μ 1) := by
  intro μ
  obtain ⟨_,hs,hpush⟩ := pushforward_for_holomorphic_tests hd hΦ hσ ht
  have he : schCompHilbertSum Φ = schHilbertSum μ := by
    refine tsum_congr fun a => ?_
    simpa only [ENNReal.rpow_two] using hpush 2 (by norm_num) (schMonomial a)
      (schMonomial_diff a).continuous (schMonomial_diff a).differentiableOn
  rw [he]
  refine ⟨rfl,schHilbert_iff μ hs,fun h => ?_⟩
  have ho := schHilbert_support μ hs h
  exact ⟨ho,schHilbert_interior μ ho⟩

end
end PolydiscLean
