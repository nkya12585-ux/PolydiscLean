import PolydiscLean.SchWeakUpper
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ] {r : ℝ}

theorem schWeak_window_strong {q : ℝ} (hq : 0 < q) (h : schWeak (schRatio μ) q ≠ ∞) :
    schWindowSum μ (2*q) ≠ ∞ :=
  schWeak_strong hq h fun i => ENNReal.div_ne_top (measure_ne_top _ _)
    (ENNReal.ofReal_pos.mpr (schVolume_pos i)).ne'

theorem cor_weak (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d) (hr : 0 < r) :
    (∃ T, schExtends hc T ∧ SchWeakClass T r) ↔ schWeak (schRatio μ) (r/2) ≠ ∞ := by
  have hq : 0 < r/2 := by positivity
  obtain ⟨L,hL,h⟩ := schWeak_upper d hr
  constructor
  · rintro ⟨T,he,ht,ι,b,hb,hs⟩
    have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top (schLowerBound_finite _ _) hs)
      (schWeakNecessary he ht hb hr hs)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hL hf) (h (schCompact_support he ht) hf).1
  · intro hw
    have hf := ne_top_of_le_ne_top hw (schWeak_mono _ (schCell_le μ))
    obtain ⟨T,he,ht,ι,b,hb,_⟩ := schSufficient hc (show 0 < 2*(r/2) by positivity) (schWeak_window_strong hq hw)
    exact ⟨T,he,ht,ι,b,hb,ne_top_of_le_ne_top (ENNReal.mul_ne_top hL hf)
      ((h (schCompact_support he ht) hf).2 he hb)⟩

theorem cor_weak_estimate (d : ℕ) (hr : 0 < r) :
    ∃ L D : ℝ≥0∞, L ≠ ∞ ∧ D ≠ ∞ ∧
    ∀ {ν : Measure (Fin d → ℂ)} [IsFiniteMeasure ν] {hc : ∀ᵐ w ∂ν, w ∈ closedPolydisc d}
      {T : schHardy d →L[ℂ] Lp ℂ 2 ν}, schExtends hc T → SchWeakClass T r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)}, SchSingularBasis T b →
      (∀ᵐ w ∂ν, w ∈ polydisc d) ∧
      schWeakPower T b r ≤ L * schWeak (schCellRatio ν) (r/2) ∧
      schWeak (schCellRatio ν) (r/2) ≤ schWeak (schRatio ν) (r/2) ∧
      schWeak (schRatio ν) (r/2) ≤ D * schWeakPower T b r := by
  obtain ⟨L,hL,h⟩ := schWeak_upper d hr
  refine ⟨L,L * schLowerBound d (r/2),hL,ENNReal.mul_ne_top hL (schLowerBound_finite _ _),?_⟩
  intro ν _ hc T he ht ι b hb
  have ho := schCompact_support he ht.1
  have hm := schWeak_mono (r/2) (schCell_le ν)
  have hf := ne_top_of_le_ne_top ((cor_weak hc hr).mp ⟨T,he,ht⟩) hm
  obtain ⟨hu,hv⟩ := h ho hf
  have hw := hv he hb
  have hs := ne_top_of_le_ne_top (ENNReal.mul_ne_top hL hf) hw
  rw [mul_assoc]
  exact ⟨ho,hw,hm,hu.trans (mul_le_mul' le_rfl (schWeakNecessary he ht.1 hb hr hs))⟩

end
end PolydiscLean
