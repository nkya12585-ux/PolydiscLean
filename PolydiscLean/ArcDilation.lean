import PolydiscLean.ArcMaximal
open MeasureTheory Finset Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def arcFamilyPower {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {N : ℕ} (p : ℝ) (S : Fin N → Set Circle1) (v : Fin N → X → ℂ) :=
  ∫⁻ u, ∫⁻ x, (∑ i, (S i).indicator (fun _ => ‖v i u‖ₑ ^ 2) x) ^ (p/2) ∂haar1 ∂μ

theorem eq_max {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr2 : r < 2) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X)
      (N : ℕ) (q t : Fin N → ℝ) (v : Fin N → X → ℂ) (c : ℝ),
      1 ≤ c → (∀ i, 0 < t i ∧ t i ≤ 1) →
      arcFamilyPower μ p (fun i => expandedArc (q i) (t i) c) v ≤
        C * ENNReal.ofReal (2*c) ^ (p/r) * arcFamilyPower μ p (fun i => circleArc (q i) (t i)) v := by
  obtain ⟨C,hC,h⟩ := expanded_mixed ((one_lt_div hr).mpr hrp) ((one_lt_div hr).mpr hr2)
  refine ⟨C,hC,?_⟩
  intro X _ μ N q t v c hc ht
  have hp : 0 < p := hr.trans hrp
  have hc₀ : (ENNReal.ofReal (2*c)) ^ (p/r) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  unfold arcFamilyPower
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hC hc₀)]
  apply lintegral_mono
  intro u
  let w := fun i => ((‖v i u‖ ^ r : ℝ) : ℂ)
  have e (i : Fin N) (S : Set Circle1) (x : Circle1) :
      ‖S.indicator (fun _ => w i) x‖ₑ ^ (2/r) = S.indicator (fun _ => ‖v i u‖ₑ ^ 2) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx,← ofReal_norm]
      unfold w
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,ofReal_norm,
        ← ENNReal.rpow_mul,show r*(2/r)=2 by field_simp,ENNReal.rpow_two]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,eNorm_zero,ENNReal.zero_rpow_of_pos (by positivity)]
  have h' := h N q t w c hc ht
  have ex : (p/r)/(2/r) = p/2 := by field_simp
  unfold expandedCoeffs arcCoeffs at h'
  simp_rw [e,ex] at h'
  exact h'
end
end PolydiscLean
