import PolydiscLean.LocalAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Metric Real Set
open scoped ENNReal
namespace PolydiscLean

theorem polar_ball_integral (F : ℂ → ℝ) {R : ℝ} (hR : 0 < R)
    (hF : ContinuousOn F (closedBall 0 R)) :
    (∫ w in ball 0 R, F w) =
    ∫ s in Ioo 0 R, ∫ θ in Ioo (-π) π, s * F (circleMap 0 s θ) := by
  have e (p : ℝ × ℝ) :
      Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I]
    simp
  have h := Complex.integral_comp_polarCoord_symm ((ball (0:ℂ) R).indicator F)
  rw [integral_indicator measurableSet_ball] at h
  rw [← h]
  simp_rw [e,smul_eq_mul]
  have move (p : ℝ × ℝ) : p.1 * (ball (0:ℂ) R).indicator F (circleMap 0 p.1 p.2) =
      ({p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R}).indicator
        (fun p => p.1 * F (circleMap 0 p.1 p.2)) p := by
    let S := {p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R}
    change _ = S.indicator _ p
    by_cases hs : p ∈ S
    · rw [indicator_of_mem hs,indicator_of_mem (show circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R from hs)]
    · rw [indicator_of_notMem hs,indicator_of_notMem (show circleMap 0 p.1 p.2 ∉ ball (0:ℂ) R from hs),mul_zero]
  simp_rw [move]
  let T := Ioi (0:ℝ) ×ˢ Ioo (-π) π
  have m : MeasurableSet {p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R} :=
    (show IsOpen {p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R} by
      simp only [mem_ball,dist_zero_right]
      exact isOpen_lt (by
      show Continuous fun p : ℝ × ℝ => ‖circleMap 0 p.1 p.2‖
      simp_rw [norm_circleMap_zero]
      exact continuous_fst.abs) continuous_const).measurableSet
  have e' : {p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R} ∩ T =
      Ioo 0 R ×ˢ Ioo (-π) π := by
    ext p
    simp only [T,mem_inter_iff,mem_setOf_eq,mem_ball,dist_zero_right,norm_circleMap_zero,
      mem_prod,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h,hr,hθ⟩
      exact ⟨⟨hr,(le_abs_self p.1).trans_lt h⟩,hθ⟩
    · rintro ⟨⟨hr,h⟩,hθ⟩
      exact ⟨(abs_of_pos hr).symm ▸ h,hr,hθ⟩
  change (∫ p in T, ({p : ℝ × ℝ | circleMap 0 p.1 p.2 ∈ ball (0:ℂ) R}).indicator
    (fun p => p.1 * F (circleMap 0 p.1 p.2)) p) = _
  rw [integral_indicator m,Measure.restrict_restrict m,e']
  change (∫ x in Ioo (0:ℝ) R ×ˢ Ioo (-π) π, x.1 * F (circleMap 0 x.1 x.2) ∂((volume : Measure ℝ).prod volume)) = _
  rw [← Measure.prod_restrict]
  apply integral_prod
  rw [Measure.prod_restrict]
  let K := Icc (0:ℝ) R ×ˢ Icc (-π) π
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hm : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    simp only [circleMap_zero]
    fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) K (closedBall 0 R) := by
    intro p hp
    rw [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_nonneg hp.1.1]
    exact hp.1.2
  have hcont := continuous_fst.continuousOn.mul (hF.comp hm.continuousOn hmaps)
  exact (hcont.integrableOn_compact hK).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
end PolydiscLean
