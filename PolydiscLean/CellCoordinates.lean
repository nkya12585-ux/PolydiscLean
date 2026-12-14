import PolydiscLean.CellEnergySum
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Finset
open scoped ENNReal

namespace PolydiscLean
noncomputable section

theorem cell_L2_coordinates {X Z : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (μ : Measure X) (V : Submodule ℂ (Lp ℂ 2 μ)) [FiniteDimensional ℂ V]
    (F : Z → V) (S : Set Z) (hF : DifferentiableOn ℂ F S)
    (P : Z → X → ℂ) (hP : ∀ z, MemLp (P z) 2 μ)
    (he : ∀ z, (F z : Lp ℂ 2 μ) = (hP z).toLp (P z)) :
    ∃ a : Fin (Module.finrank ℂ V) → Z → ℂ,
      (∀ j, DifferentiableOn ℂ (a j) S) ∧
      ∀ z, ∑ j, ‖a j z‖ ^ 2 = ∫ w, ‖P z w‖^2 ∂μ := by
  let b := stdOrthonormalBasis ℂ V
  refine ⟨fun j z => innerSL ℂ (b j) (F z), ?_, ?_⟩
  · intro j
    exact (innerSL ℂ (b j)).differentiable.comp_differentiableOn hF
  · intro z
    have hnorm : ∑ j, ‖innerSL ℂ (b j) (F z)‖^2 = ‖F z‖^2 := by
      simp_rw [innerSL_apply_apply,← b.repr_apply_apply]
      rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]
    rw [hnorm]
    change ‖(F z : Lp ℂ 2 μ)‖^2 = _
    rw [he]
    have q := lp_energy (hP z)
    unfold squareEnergy at q
    have hi := (hP z).integrable_norm_pow (show (2:ℕ) ≠ 0 by decide)
    have hn : 0 ≤ᵐ[μ] (fun w => ‖P z w‖^2) := ae_of_all _ fun _ => sq_nonneg _
    apply (ENNReal.ofReal_eq_ofReal_iff (by positivity) (integral_nonneg (fun _ => sq_nonneg _))).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi hn]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using q

theorem finite_sum_L2_coordinates {X Z I : Type*} [MeasurableSpace X] [Fintype I]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (μ : Measure X) (φ : I → X → ℂ) (hφ : ∀ i, MemLp (φ i) 2 μ)
    (c : I → Z → ℂ) (S : Set Z) (hc : ∀ i, DifferentiableOn ℂ (c i) S) :
    ∃ n : ℕ, ∃ a : Fin n → Z → ℂ,
      (∀ j, DifferentiableOn ℂ (a j) S) ∧
      ∀ z, ∑ j, ‖a j z‖^2 = ∫ w, ‖∑ i, c i z * φ i w‖^2 ∂μ := by
  classical
  let v := fun i => (hφ i).toLp (φ i)
  let V := Submodule.span ℂ (Set.range v)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let bv : I → V := fun i => ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  let F : Z → V := fun z => ∑ i, c i z • bv i
  have hd : DifferentiableOn ℂ F S := by
    apply DifferentiableOn.fun_sum
    intro i _
    exact (hc i).smul_const (bv i)
  let P : Z → X → ℂ := fun z => ∑ i, c i z • φ i
  have facts (z : Z) (s : Finset I) :
      ∃ h : MemLp (∑ i ∈ s, c i z • φ i) 2 μ,
        h.toLp (∑ i ∈ s, c i z • φ i) = ∑ i ∈ s, c i z • v i := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [sum_empty] using
        (show ∃ h : MemLp (0 : X → ℂ) 2 μ, h.toLp 0 = 0 from
          ⟨MemLp.zero, MemLp.toLp_zero _⟩)
    | @insert i s hi ih =>
      obtain ⟨h,he⟩ := ih
      rw [sum_insert hi,sum_insert hi]
      refine ⟨((hφ i).const_smul (c i z)).add h,?_⟩
      rw [MemLp.toLp_add ((hφ i).const_smul (c i z)) h,MemLp.toLp_const_smul,he]
  have hP (z : Z) : MemLp (P z) 2 μ := (facts z univ).choose
  have he (z : Z) : (F z : Lp ℂ 2 μ) = (hP z).toLp (P z) := by
    simp only [F,Submodule.coe_sum,Submodule.coe_smul,bv]
    exact (facts z univ).choose_spec.symm
  obtain ⟨a,had,ha⟩ := cell_L2_coordinates μ V F S hd P hP he
  exact ⟨_,a,had,by simpa only [P,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ha⟩

theorem continuous_memLp_cell (f : ℂ → ℂ) (hf : Continuous f) (center : ℂ) (r : ℝ) :
    MemLp f 2 (areaMeasure.restrict (Metric.ball center r)) := by
  let μ := areaMeasure.restrict (Metric.ball center r)
  have hvol : (volume : Measure ℂ) (Metric.ball center r) < ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall center r).measure_lt_top
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    unfold μ
    rw [Measure.restrict_apply_univ]
    change ((ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ)) (Metric.ball center r) < ∞
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top (by finiteness) hvol
  obtain ⟨C,hC⟩ := (isCompact_closedBall center r).exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := areaMeasure) measurableSet_ball] with z hz
  exact hC z (Metric.ball_subset_closedBall hz)

theorem finite_cell_polynomial_coordinates {Z I : Type*} [Fintype I]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (center : ℂ) (r : ℝ) (d : I → ℕ) (c : I → Z → ℂ)
    (S : Set Z) (hc : ∀ i, DifferentiableOn ℂ (c i) S) :
    ∃ n : ℕ, ∃ a : Fin n → Z → ℂ,
      (∀ j, DifferentiableOn ℂ (a j) S) ∧
      ∀ z, ∑ j, ‖a j z‖^2 =
        ∫ w in Metric.ball center r, ‖∑ i, c i z * (w-center)^d i‖^2 ∂areaMeasure :=
  finite_sum_L2_coordinates _ _ (fun i =>
    continuous_memLp_cell _ ((continuous_id.sub continuous_const).pow (d i)) center r) c S hc

end
end PolydiscLean
