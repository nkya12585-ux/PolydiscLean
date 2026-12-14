import PolydiscLean.TrigIndicator
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem StrictBlowup.not_oriented {μ : Measure DiscPoint} [IsFiniteMeasure μ]
    (h : StrictBlowup μ) (hs : ∀ᵐ w ∂μ, w ∈ polydisc 2)
    {p : ℝ} (hp : 2 ≤ p) {C : ℝ≥0∞} (hc : C ≠ ∞) (hb : OrientedBound μ p C) : False := by
  obtain ⟨k,hk⟩ := exists_nat_gt p
  have hk' : p ≤ (↑(2*(k+1) : ℕ) : ℝ) := by push_cast; linarith
  let D := projBound p k (projBound p k C)
  let c := ENNReal.ofReal ((1/50:ℝ)^2) ^ p
  have hd : D ≠ ∞ := projBound_finite hp _ (projBound_finite hp _ hc)
  have hc' : 0 < c.toReal := by
    unfold c
    rw [← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (sq_nonneg _)]
    positivity
  let A := (3*D.toReal+1)/c.toReal
  obtain ⟨U,ho,_,hu,hv,hm⟩ := h 1 A zero_lt_one (by unfold A; positivity)
  have hn : Uᶜ.Nonempty := by
    by_contra! he
    have he' : U = univ := by simpa using he
    rw [he'] at hv
    simp at hv
  have hh : c * μ (strictTent U) ≤ D * ENNReal.ofReal (3*haar2.real U) :=
    (trigIndicator_lower hs hp ho).trans (hb.indicator hs hp hk' ho hn hu)
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hd ENNReal.ofReal_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at hl
  unfold A at hm
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc'] at hm
  simp only [measureReal_def] at hl hu hm
  nlinarith

theorem OpenExample.reflect_unbounded {Φ W} (H : OpenExample Φ W) {p : ℝ} (hp : 0 < p) :
    ¬ PolyBound (((torusMeasure 2).map W).map reflectFirst) p := by
  intro h
  obtain ⟨q,hq,hb⟩ := h.lift hp
  obtain ⟨C,hc,ho⟩ := orientedBound_exists (H.polyBound hq) hb
  exact H.strict.not_oriented H.toInteriorTrace.support hq hc ho

end
end PolydiscLean

