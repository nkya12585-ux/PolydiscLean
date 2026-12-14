import PolydiscLean.SchPoissonCell
open MeasureTheory Set Finset
namespace PolydiscLean
noncomputable section

def schArc (i : DyadicIndex) := circleArc (dyadicCenter i) (scaleWidth i.1)

theorem schArc_subset (i : DyadicIndex) : schArc i ⊆ dyadicBase i := by
  apply Set.image_mono
  intro x hx
  simp only [Set.mem_Ioo,dyadicCenter,scaleWidth] at hx
  simp only [dyadicArcLift,Set.mem_Ico,Int.cast_natCast,Int.cast_add,Int.cast_one]
  constructor <;> linarith [hx.1,hx.2]

theorem schNode_lt (i : DyadicIndex) : ‖schNode i‖ < 1 := by
  rw [schNode_norm]
  linarith [scaleWidth_pos i.1]

theorem schPoisson_arc (i : DyadicIndex) {y : Circle1} (hy : y ∈ schArc i) (x : Circle1) :
    discPoisson (schNode i) x ≤
      338 * discPoisson (((1-scaleWidth i.1:ℝ):ℂ)*boundaryPoint x) y := by
  rw [schPoisson_swap]
  have ht := scaleWidth_pos i.1
  have hl := scaleWidth_le_one i.1
  refine schPoisson_compare ht (by rw [schNode_norm]; linarith)
    (by rw [schNode_norm]; linarith) (node_norm hl (norm_boundaryPoint _)) ?_ x
  obtain ⟨a,ha,rfl⟩ := hy
  have hh : |dyadicCenter i - a| ≤ scaleWidth i.1 / 2 :=
    abs_le.mpr ⟨by linarith [ha.2],by linarith [ha.1]⟩
  rw [schNode,windowNode,schDirection,windowNode,← mul_sub,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith : 1-scaleWidth i.1 ≤ 1)).trans ?_
  refine (arc_chord _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le,mul_lt_mul_of_pos_right Real.pi_lt_four ht]

theorem schPoisson_level (n : ℕ) (x : Circle1) :
    ∑ k : Fin (2^n), scaleWidth n * discPoisson (schNode ⟨n,k⟩) x ≤ 338 := by
  let z := (((1-scaleWidth n:ℝ):ℂ)*boundaryPoint x)
  have hz : ‖z‖ < 1 := by
    have he : ‖z‖ = 1-scaleWidth n := node_norm (scaleWidth_le_one _) (norm_boundaryPoint _)
    rw [he]
    linarith [scaleWidth_pos n]
  let g := fun k : Fin (2^n) => (schArc ⟨n,k⟩).indicator
    (fun _ => discPoisson (schNode ⟨n,k⟩) x)
  have hi (k) : Integrable (g k) haar1 :=
    (integrable_const _).indicator (measurable_circleArc _ _)
  have he (k) : scaleWidth n * discPoisson (schNode ⟨n,k⟩) x = ∫ y, g k y ∂haar1 := by
    simp only [g,schArc,integral_indicator (measurable_circleArc _ _),setIntegral_const,
      Measure.real,circleArc_mass _ (scaleWidth_le_one _),ENNReal.toReal_ofReal (scaleWidth_pos _).le,
      smul_eq_mul]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  have hj : Integrable (discPoisson z) haar1 :=
    (continuous_discPoisson hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : (∫ y, 338 * discPoisson z y ∂haar1) = 338 := by
    rw [integral_const_mul,discPoisson_mass hz,mul_one]
  refine le_trans ?_ hh.le
  refine integral_mono (integrable_finsetSum _ (fun k _ => hi k)) (hj.const_mul _) fun y => ?_
  by_cases h : ∃ k : Fin (2^n), y ∈ schArc ⟨n,k⟩
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · rw [show g k y = _ from indicator_of_mem hk (fun _ => discPoisson (schNode ⟨n,k⟩) x)]
      exact schPoisson_arc _ hk x
    intro l _ hl
    apply indicator_of_notMem
    intro hly
    have eq := schBase_unique (schArc_subset _ hly) (schArc_subset _ hk) rfl
    exact hl (by simpa using eq)
  · push Not at h
    rw [sum_eq_zero (fun k _ => show g k y = 0 from indicator_of_notMem (h k) _)]
    exact mul_nonneg (by norm_num) (discPoisson_pos hz y).le

end
end PolydiscLean

