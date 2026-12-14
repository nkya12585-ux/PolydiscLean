import PolydiscLean.DyadicDistance
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

def rectangleTail (μ : Measure (Fin 2 → ℂ)) :=
  ⨅ s : Ioi (0:ℝ), rectanglePower μ s.val

def collarRectangleLimit (μ : Measure (Fin 2 → ℂ)) :=
  ⨅ n, rectanglePower (μ.restrict (polydiscCollar 2 (radii n).val)) 1

theorem rectangleTail_bounds (μ : Measure (Fin 2 → ℂ)) :
    dyadicTail μ ≤ rectangleTail μ ∧ rectangleTail μ ≤ 36 * dyadicTail μ ∧
    rectangleTail μ ≤ collarRectangleLimit μ ∧ collarRectangleLimit μ ≤ 4 * rectangleTail μ := by
  refine ⟨?_,?_,?_,?_⟩
  · refine le_iInf fun s => ?_
    have hs : 0 < s.val := s.property
    refine (iInf_le (fun t : Ioi (0:ℝ) => dyadicAreaPower μ t.val)
      ⟨s.val^2,by change 0 < s.val^2; positivity⟩).trans
      (le_trans ?_ (dyadicPower_le_rectangle μ s.val))
    refine iSup_mono fun R => iSup_le fun h => le_iSup_of_le ?_ le_rfl
    have hle := (dyadicArea_bounds R).1.trans h
    change _ ≤ s.val ^ 2 at hle
    exact le_of_sq_le_sq hle hs.le
  · unfold dyadicTail
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun s => ?_
    have hs : 0 < s.val := s.property
    refine (iInf_le (fun t : Ioi (0:ℝ) => rectanglePower μ t.val)
      ⟨s.val/2,half_pos hs⟩).trans ((rectangle_le_dyadicPower μ _).trans
        (mul_le_mul' le_rfl ?_))
    refine iSup_mono fun R => iSup_le fun h => le_iSup_of_le ?_ le_rfl
    exact (dyadicArea_bounds R).2.trans (h.trans ((min_le_left _ _).trans (by linarith)))
  · refine le_iInf fun n => ?_
    have h := sub_pos.mpr (radii n).property.2
    exact (iInf_le (fun t : Ioi (0:ℝ) => rectanglePower μ t.val)
      ⟨_,half_pos h⟩).trans (collar_rectangle_lower μ (half_lt_self h))
  · unfold rectangleTail
    rw [ENNReal.mul_iInf_of_ne (by norm_num) (by norm_num)]
    refine le_iInf fun s => ?_
    have hs : 0 < s.val := s.property
    obtain ⟨n,hn⟩ := ((tendsto_order.mp radii_tendsto).1 (1-s.val) (by linarith)).exists
    exact (iInf_le (fun k => rectanglePower
      (μ.restrict (polydiscCollar 2 (radii k).val)) 1) n).trans
        (collar_rectangle_upper μ hs hn.le)

theorem dyadicPower_one (μ : Measure (Fin 2 → ℂ)) :
    dyadicPower μ 1 = ⨆ R, dyadicRatio μ R := by
  apply le_antisymm
  · exact iSup_mono fun _ => iSup_le fun _ => le_rfl
  · exact iSup_mono fun R => le_iSup_of_le
      ((min_le_left _ _).trans (scaleWidth_le_one _)) le_rfl

theorem dyadic_bounded_comparison (μ : Measure (Fin 2 → ℂ)) :
    (⨆ R, dyadicRatio μ R) ≤ rectanglePower μ 1 ∧
    rectanglePower μ 1 ≤ 36 * ⨆ R, dyadicRatio μ R := by
  rw [← dyadicPower_one]
  exact ⟨dyadicPower_le_rectangle μ 1, by simpa using rectangle_le_dyadicPower μ 1⟩

theorem dyadic_tail_le_window_limit {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) →
      dyadicTail μ ≤ C * collarWindowLimit μ p := by
  obtain ⟨K,hK,H⟩ := rectanglePower_le_window hp
  refine ⟨K+1,by finiteness,fun μ hμ => ?_⟩
  obtain ⟨h,_,h',_⟩ := rectangleTail_bounds μ
  refine (h.trans h').trans ?_
  unfold collarWindowLimit
  rw [ENNReal.mul_iInf_of_ne (by positivity) (by finiteness)]
  exact iInf_mono fun n => (H _ (ae_restrict_of_ae hμ) 1).trans (mul_le_mul' le_self_add le_rfl)

end
end PolydiscLean
