import PolydiscLean.RectangleCover
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem bidiscBox_flip (j : Fin 2) (a t b u : ℝ) :
    bidiscBox j a t b u = bidiscBox (j.succAbove 0) b u a t := by
  have h : (j.succAbove 0).succAbove 0 = j := by fin_cases j <;> decide
  ext w
  simp only [bidiscBox, mem_setOf_eq, h, and_comm]

theorem collar_rectangle_upper (μ : Measure (Fin 2 → ℂ)) {s r : ℝ}
    (hs : 0 < s) (hr : 1-s ≤ r) :
    rectanglePower (μ.restrict (polydiscCollar 2 r)) 1 ≤ 4 * rectanglePower μ s := by
  unfold rectanglePower
  refine iSup_le fun j => iSup_le fun a => iSup_le fun t => iSup_le fun b =>
    iSup_le fun u => iSup_le fun ht => iSup_le fun hu => ?_
  apply (ENNReal.div_le_iff (mul_ne_zero (ENNReal.ofReal_pos.mpr ht.1).ne'
    (ENNReal.ofReal_pos.mpr hu.1).ne') (by finiteness)).mpr
  let V := ENNReal.ofReal t * ENNReal.ofReal u
  let R := rectanglePower μ s
  have h4 : R * V ≤ 4 * R * V := by
    exact mul_le_mul' (by simpa using mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 4) (le_refl R)) le_rfl
  rw [Measure.restrict_apply (bidiscBox_measurable _ _ _ _ _)]
  by_cases hts : t ≤ s
  · exact (measure_mono inter_subset_left).trans
      ((bidiscBox_mass μ j a b ⟨ht.1,hts,ht.2.2⟩ hu).trans h4)
  by_cases hus : u ≤ s
  · refine (measure_mono inter_subset_left).trans (le_trans ?_ h4)
    rw [bidiscBox_flip]
    unfold V
    rw [mul_comm (ENNReal.ofReal t)]
    exact bidiscBox_mass μ _ b a ⟨hu.1,hus,hu.2⟩ ⟨ht.1,ht.2.2⟩
  let A := fun i : Fin 2 => {w ∈ bidiscBox j a t b u | 1-s ≤ ‖w i‖}
  have hsub : bidiscBox j a t b u ∩ polydiscCollar 2 r ⊆ A j ∪ A (j.succAbove 0) := by
    rintro w ⟨hw,i,hi⟩
    by_cases h : i = j
    · subst i
      exact Or.inl ⟨hw,hr.trans hi.le⟩
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    rw [Subsingleton.elim k 0] at hi
    exact Or.inr ⟨hw,hr.trans hi.le⟩
  have h₁ : μ (A j) ≤ 2 * R * V :=
    bidiscBox_shallow_mass μ j a b hs (le_of_not_ge hts) ht.2.2 hu
  have h₂ : μ (A (j.succAbove 0)) ≤ 2 * R * V := by
    unfold A V
    rw [bidiscBox_flip, mul_comm (ENNReal.ofReal t)]
    exact bidiscBox_shallow_mass μ _ b a hs (le_of_not_ge hus) hu.2 ⟨ht.1,ht.2.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_))
  change _ = 4 * R * V
  ring

theorem collar_rectangle_lower (μ : Measure (Fin 2 → ℂ)) {s r : ℝ}
    (hs : s < 1-r) :
    rectanglePower μ s ≤ rectanglePower (μ.restrict (polydiscCollar 2 r)) 1 := by
  unfold rectanglePower
  refine iSup_mono fun j => iSup_mono fun a => iSup_mono fun t => iSup_mono fun b =>
    iSup_mono fun u => iSup_le fun ht => le_iSup_of_le ⟨ht.1,ht.2.2,ht.2.2⟩
      (iSup_mono fun hu => ?_)
  have hsub : bidiscBox j a t b u ⊆ polydiscCollar 2 r := by
    intro w hw
    exact ⟨j, lt_of_lt_of_le (by linarith [ht.2.1] : r < 1-t)
      (discWindow_depth ht.2.2 hw.1).1⟩
  rw [Measure.restrict_apply (bidiscBox_measurable _ _ _ _ _), inter_eq_self_of_subset_left hsub]

end
end PolydiscLean
