import PolydiscLean.FastPhase
open MeasureTheory Filter Set
open scoped Topology
namespace PolydiscLean
noncomputable section
namespace FastPhase

variable {X : Type} [NormedAddCommGroup X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : FastPhase X) (μ : Measure X) [IsProbabilityMeasure μ] [Measure.IsAddRightInvariant μ]

theorem average_shift {F : X × Circle1 → ℝ} (hf : Continuous F) {δ ε : ℝ}
    (h : ∀ x x' y, dist x x' < δ → |F (x,y) - F (x',y)| ≤ ε)
    {n : ℕ} (hn : ∀ y : Circle1, ∃ z : X, ‖z‖ < δ ∧ P.wave n z = y) (y : Circle1) :
    |(∫ x, F (x,P.wave n x) ∂μ) - ∫ x, F (x,P.wave n x + y) ∂μ| ≤ ε := by
  obtain ⟨z,hz,he⟩ := hn y
  rw [← integral_add_right_eq_self (fun x => F (x,P.wave n x)) z]
  have hc : Continuous (fun x => P.wave n x + y) := (P.wave_cont n).add continuous_const
  have hu (x) : P.wave n (x+z) = P.wave n x + y := by
    rw [← he,wave,wave,wave,map_add,smul_add]
  simp_rw [hu]
  have hi : Integrable (fun x => F (x+z,P.wave n x+y)) μ :=
    compact_integrable (hf.comp ((continuous_id.add continuous_const).prodMk hc))
  have hj : Integrable (fun x => F (x,P.wave n x+y)) μ :=
    compact_integrable (hf.comp (continuous_id.prodMk hc))
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi.sub hj).norm (integrable_const ε) ?_).trans_eq (by simp)
  intro x
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  exact h (x+z) x _ (by simpa using hz)

theorem average {F : X × Circle1 → ℝ} (hf : Continuous F) :
    Tendsto (fun n => ∫ x, F (x,P.wave n x) ∂μ) atTop
      (𝓝 (∫ x, ∫ y, F (x,y) ∂haar1 ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (half_pos hε)
  filter_upwards [P.small_shift hδ] with n hn
  let G := fun z : X × Circle1 => F (z.1,P.wave n z.1+z.2)
  have hg : Continuous G := hf.comp (continuous_fst.prodMk
    (((P.wave_cont n).comp continuous_fst).add continuous_snd))
  have hi : Integrable G (μ.prod haar1) := compact_integrable hg
  let A := ∫ x, F (x,P.wave n x) ∂μ
  have he : (∫ x, ∫ y, F (x,y) ∂haar1 ∂μ) = ∫ y, ∫ x, G (x,y) ∂μ ∂haar1 := by
    rw [← integral_prod_symm _ hi,integral_prod _ hi]
    exact integral_congr_ae (ae_of_all _ fun x =>
      (integral_add_left_eq_self (fun y => F (x,y)) (P.wave n x)).symm)
  rw [he,Real.dist_eq]
  have ha : (∫ _ : Circle1, A ∂haar1) = A := by simp
  change |A - _| < _
  rw [← ha,← integral_sub (integrable_const _) hi.integral_prod_right,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  refine lt_of_le_of_lt (integral_mono ((integrable_const A).sub hi.integral_prod_right).norm
    (integrable_const (ε/2)) ?_) (by simpa using half_lt_self hε)
  intro y
  simp only [Pi.sub_apply,Real.norm_eq_abs]
  refine P.average_shift μ hf (δ := δ) ?_ hn y
  intro x x' u hu
  rw [← Real.dist_eq]
  exact (h (a := (x,u)) (b := (x',u)) (by simpa [Prod.dist_eq,hδ] using hu)).le

end FastPhase
end
end PolydiscLean

