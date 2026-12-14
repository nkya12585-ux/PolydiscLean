import PolydiscLean.SchLayer
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

def schLowerBound (d : ℕ) (q : ℝ) := ((schCut d)^q)⁻¹ * schCountBound d

theorem schLowerBound_finite (d : ℕ) (q : ℝ) : schLowerBound d q ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (ENNReal.rpow_pos (schCut_pos _) (schCut_finite _)).ne') (schCountBound_finite d)

theorem schNecessary {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d}
    {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (he : schExtends hc T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) (hs : schSpectralPower T b (2*q) ≠ ∞) :
    schCellSum μ q ≤ schLowerBound d q * schSpectralPower T b (2*q) := by
  let f := fun R => (schCut d * schCellRatio μ R)^q
  let g := fun i => ‖T (b i)‖ₑ ^ (2*q)
  have hf (R) : f R ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le
    (ENNReal.mul_ne_top (schCut_finite d) (schRatio_finite R))
  have h0 := (schCut_pos d).ne'
  have h1 := schCut_finite d
  have hh : ∑' R, f R ≤ schCountBound d * ∑' i, g i := by
    refine schLayer_bound f g hf hs (schCountBound_finite d) ?_
    intro t _ S s hS h
    refine schCount he ht hb (t := t^q⁻¹ / schCut d) ?_ ?_
    · intro i hi
      rw [ENNReal.mul_div_cancel h0 h1]
      have hu := ENNReal.rpow_le_rpow (h i hi) (inv_nonneg.mpr hq.le)
      unfold g at hu
      rwa [← ENNReal.rpow_mul,mul_assoc,mul_inv_cancel₀ hq.ne',mul_one,ENNReal.rpow_two] at hu
    · intro R hr
      have hu := ENNReal.rpow_lt_rpow (hS R hr) (inv_pos.mpr hq)
      unfold f at hu
      rw [← ENNReal.rpow_mul,mul_inv_cancel₀ hq.ne',ENNReal.rpow_one,mul_comm] at hu
      exact (ENNReal.div_lt_iff (Or.inl h0) (Or.inl h1)).mpr hu
  unfold f at hh
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,ENNReal.tsum_mul_left] at hh
  have hu := mul_le_mul' (le_refl ((schCut d)^q)⁻¹) hh
  rw [← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.rpow_pos (schCut_pos _) h1).ne'
    (ENNReal.rpow_ne_top_of_nonneg hq.le h1),one_mul,← mul_assoc] at hu
  exact hu

theorem theorem_sch (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {r : ℝ} (hr : 0 < r) :
    (∃ T, schExtends hc T ∧ SchClass T r) ↔ schWindowSum μ (r/2) ≠ ∞ := by
  have hq : 0 < r/2 := by positivity
  constructor
  · rintro ⟨T,he,ht,ι,b,hb,hs⟩
    rw [sch_sum_iff hq μ hc]
    have h : schSpectralPower T b (2*(r/2)) ≠ ∞ := by rwa [show 2*(r/2) = r by ring]
    exact ⟨schCompact_support he ht,ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (schLowerBound_finite _ _) h) (schNecessary he ht hb hq h)⟩
  · intro hs
    simpa only [show 2*(r/2) = r by ring] using schSufficient hc hq hs

theorem theorem_sch_estimate {r : ℝ} (hr : 0 < r) :
    ∃ C D : ℝ≥0∞, C ≠ ∞ ∧ D ≠ ∞ ∧
    ∀ {ν : Measure (Fin d → ℂ)} [IsFiniteMeasure ν] {hc : ∀ᵐ w ∂ν, w ∈ closedPolydisc d}
      {T : schHardy d →L[ℂ] Lp ℂ 2 ν}, schExtends hc T → SchClass T r →
    ∀ {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)}, SchSingularBasis T b →
      (∀ᵐ w ∂ν, w ∈ polydisc d) ∧
      schSpectralPower T b r ≤ C * schCellSum ν (r/2) ∧
      schCellSum ν (r/2) ≤ schWindowSum ν (r/2) ∧
      schWindowSum ν (r/2) ≤ D * schSpectralPower T b r := by
  have hq : 0 < r/2 := by positivity
  obtain ⟨L,hL,hcomp⟩ := sch_window_comparison d hq
  refine ⟨schPowerBound d (r/2),L * schLowerBound d (r/2),schPowerBound_finite d hq,
    ENNReal.mul_ne_top hL (schLowerBound_finite _ _),?_⟩
  intro ν _ hc T he ht ι b hb
  obtain ⟨ht,_,a,ha,hs⟩ := ht
  have ho := schCompact_support he ht
  have h : schSpectralPower T b (2*(r/2)) ≠ ∞ := by
    rwa [show 2*(r/2) = r by ring,hb.power_eq ha]
  have hu := schUpper he ht hb hq
  have hl := schNecessary he ht hb hq h
  rw [show 2*(r/2) = r by ring] at hu hl
  refine ⟨ho,hu,(hcomp ν ho).1,(hcomp ν ho).2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul' le_rfl hl

end
end PolydiscLean

