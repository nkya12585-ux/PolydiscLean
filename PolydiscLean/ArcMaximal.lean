import PolydiscLean.ExpandedArc
open MeasureTheory Finset Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def arcCoeffs {N : ℕ} (a t : Fin N → ℝ) (v : Fin N → ℂ) (i : Fin N) :=
  (circleArc (a i) (t i)).indicator (fun _ => v i)
def expandedCoeffs {N : ℕ} (a t : Fin N → ℝ) (v : Fin N → ℂ) (c : ℝ) (i : Fin N) :=
  (expandedArc (a i) (t i) c).indicator (fun _ => v i)

theorem measurable_circleArc (a t : ℝ) : MeasurableSet (circleArc a t) :=
  (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).measurableSet
theorem measurable_expandedArc (a t c : ℝ) : MeasurableSet (expandedArc a t c) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' (1:ℝ))).isClosed.measurableSet

theorem expanded_mixed {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (N : ℕ) (q t : Fin N → ℝ) (v : Fin N → ℂ) (c : ℝ),
      1 ≤ c → (∀ i, 0 < t i ∧ t i ≤ 1) →
      (∫⁻ x, (∑ i, ‖expandedCoeffs q t v c i x‖ₑ ^ b) ^ (a/b) ∂haar1) ≤
        C * ENNReal.ofReal (2*c) ^ a *
          ∫⁻ x, (∑ i, ‖arcCoeffs q t v i x‖ₑ ^ b) ^ (a/b) ∂haar1 := by
  obtain ⟨C,hC,h⟩ := periodic_maximal_bound ha hb
  refine ⟨C,hC,?_⟩
  intro N q t v c hc ht
  let f := arcCoeffs q t v
  let g := expandedCoeffs q t v c
  have hf : ∀ i, Measurable (f i) := fun i =>
    measurable_const.indicator (measurable_circleArc (q i) (t i))
  have hg : ∀ i, Measurable (g i) := fun i =>
    measurable_const.indicator (measurable_expandedArc (q i) (t i) c)
  have a₀ : 0 ≤ a := by linarith
  have b₀ : 0 < b := by linarith
  have ab₀ : 0 ≤ a/b := by positivity
  have hfinit : (∫⁻ x, (∑ i, ‖f i x‖ₑ ^ b) ^ (a/b) ∂haar1) < ∞ := by
    apply lt_of_le_of_lt (b := ∫⁻ _ : Circle1, (∑ i, ‖v i‖ₑ ^ b) ^ (a/b) ∂haar1)
    · apply lintegral_mono
      intro x
      apply ENNReal.rpow_le_rpow _ ab₀
      apply sum_le_sum
      intro i _
      by_cases hi : x ∈ circleArc (q i) (t i)
      · simp [f,arcCoeffs,hi]
      · simp [f,arcCoeffs,hi,ENNReal.zero_rpow_of_pos b₀]
    · simp only [lintegral_const,measure_univ,mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg ab₀ (ENNReal.sum_ne_top.mpr (fun i _ =>
        ENNReal.rpow_ne_top_of_nonneg b₀.le enorm_ne_top))
  have hp := h N f hf hfinit
  have point (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) (i : Fin N) :
      ‖g i (y : Circle1)‖ₑ ≤ ENNReal.ofReal (2*c) * centeredMax (cutLift (f i)) y := by
    by_cases hi : (y : Circle1) ∈ expandedArc (q i) (t i) c
    · simp only [g,expandedCoeffs,indicator_of_mem hi]
      exact lifted_expanded_bound _ (ht i).1 hc (ht i).2 hy hi _
        (fun u hu => by simp [f,arcCoeffs,hu])
    · simp [g,expandedCoeffs,hi]
  let D := ENNReal.ofReal (2*c)
  have hD : D^a ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg a₀ ENNReal.ofReal_ne_top
  have pp (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) :
      (∑ i, ‖g i (y : Circle1)‖ₑ ^ b) ^ (a/b) ≤
        D^a * (∑ i, centeredMax (cutLift (f i)) y ^ b) ^ (a/b) := by
    calc
      _ ≤ (∑ i, (D * centeredMax (cutLift (f i)) y) ^ b) ^ (a/b) :=
        ENNReal.rpow_le_rpow (sum_le_sum (fun i _ => ENNReal.rpow_le_rpow (point y hy i) b₀.le)) ab₀
      _ = _ := by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ b₀.le,← mul_sum,
          ENNReal.mul_rpow_of_nonneg _ _ ab₀,← ENNReal.rpow_mul]
        rw [show b*(a/b)=a by field_simp]
  rw [← lift_one_period _ ((Finset.measurable_sum _ (fun i _ => (hg i).eNorm.pow_const b)).pow_const _) 0]
  simp only [zero_add]
  refine (setLIntegral_mono' measurableSet_Ioc pp).trans ?_
  rw [lintegral_const_mul' _ _ hD,mul_comm C (D^a),mul_assoc]
  exact mul_le_mul' le_rfl hp
end
end PolydiscLean
