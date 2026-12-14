import PolydiscLean.BidiscDyadic
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

abbrev DyadicRectangle := DyadicIndex × DyadicIndex

def dyadicBox (R : DyadicRectangle) : Set (Fin 2 → ℂ) :=
  {w | w 0 ∈ dyadicDisc R.1 ∧ w 1 ∈ dyadicDisc R.2}

def dyadicArea (R : DyadicRectangle) : ℝ :=
  scaleWidth R.1.1 * scaleWidth R.2.1

def dyadicRatio (μ : Measure (Fin 2 → ℂ)) (R : DyadicRectangle) :=
  μ (dyadicBox R) / ENNReal.ofReal (dyadicArea R)

def dyadicPower (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :=
  ⨆ R : DyadicRectangle, ⨆ (_ : min (scaleWidth R.1.1) (scaleWidth R.2.1) ≤ s),
    dyadicRatio μ R

theorem dyadicArea_pos (R : DyadicRectangle) : 0 < dyadicArea R :=
  mul_pos (scaleWidth_pos _) (scaleWidth_pos _)

theorem dyadicPower_le_rectangle (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :
    dyadicPower μ s ≤ rectanglePower μ s := by
  refine iSup_le fun R => iSup_le fun h => ?_
  unfold dyadicRatio
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (dyadicArea_pos R)).ne'
    ENNReal.ofReal_ne_top).mpr
  unfold dyadicArea
  rw [ENNReal.ofReal_mul (scaleWidth_pos _).le]
  have hsub : dyadicBox R ⊆ bidiscBox 0 (dyadicCenter R.1) (scaleWidth R.1.1)
      (dyadicCenter R.2) (scaleWidth R.2.1) :=
    fun _ hw => ⟨dyadicDisc_subset _ hw.1, dyadicDisc_subset _ hw.2⟩
  refine (measure_mono hsub).trans ?_
  rcases min_le_iff.mp h with h|h
  · exact bidiscBox_mass μ _ _ _ ⟨scaleWidth_pos _,h,scaleWidth_le_one _⟩
      ⟨scaleWidth_pos _,scaleWidth_le_one _⟩
  · rw [bidiscBox_flip, mul_comm (ENNReal.ofReal _)]
    exact bidiscBox_mass μ _ _ _ ⟨scaleWidth_pos _,h,scaleWidth_le_one _⟩
      ⟨scaleWidth_pos _,scaleWidth_le_one _⟩

theorem oriented_dyadic_mass (μ : Measure (Fin 2 → ℂ)) (j : Fin 2)
    (i k : DyadicIndex) {s : ℝ} (hi : scaleWidth i.1 ≤ s) :
    μ {w | w j ∈ dyadicDisc i ∧ w (j.succAbove 0) ∈ dyadicDisc k} ≤
      dyadicPower μ s * (ENNReal.ofReal (scaleWidth i.1) * ENNReal.ofReal (scaleWidth k.1)) := by
  have h (R : DyadicRectangle) (hr : min (scaleWidth R.1.1) (scaleWidth R.2.1) ≤ s) :
      μ (dyadicBox R) ≤ dyadicPower μ s * ENNReal.ofReal (dyadicArea R) :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (dyadicArea_pos R)).ne'
      ENNReal.ofReal_ne_top).mp (show dyadicRatio μ R ≤ dyadicPower μ s from
        le_iSup_of_le R (le_iSup_of_le hr le_rfl))
  rw [← ENNReal.ofReal_mul (scaleWidth_pos _).le]
  fin_cases j
  · exact h (i,k) ((min_le_left _ _).trans hi)
  · have he : {w : Fin 2 → ℂ | w 1 ∈ dyadicDisc i ∧ w 0 ∈ dyadicDisc k} = dyadicBox (k,i) := by
      ext w
      exact and_comm
    change μ {w | w 1 ∈ dyadicDisc i ∧ w 0 ∈ dyadicDisc k} ≤ _
    rw [he, mul_comm (scaleWidth i.1)]
    exact h (k,i) ((min_le_right _ _).trans hi)

theorem rectangle_le_dyadicPower (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :
    rectanglePower μ s ≤ 36 * dyadicPower μ (min (2*s) 1) := by
  refine iSup_le fun j => iSup_le fun a => iSup_le fun t => iSup_le fun b =>
    iSup_le fun u => iSup_le fun ht => iSup_le fun hu => ?_
  apply (ENNReal.div_le_iff (mul_ne_zero (ENNReal.ofReal_pos.mpr ht.1).ne'
    (ENNReal.ofReal_pos.mpr hu.1).ne') (by finiteness)).mpr
  obtain ⟨I,hI,hi⟩ := discWindow_dyadic_cover a ht.1 ht.2.2
  obtain ⟨J,hJ,hj⟩ := discWindow_dyadic_cover b hu.1 hu.2
  let B := fun l : Fin 3 × Fin 3 => {w : Fin 2 → ℂ |
    w j ∈ dyadicDisc (I l.1) ∧ w (j.succAbove 0) ∈ dyadicDisc (J l.2)}
  have hsub : bidiscBox j a t b u ⊆ ⋃ l, B l := by
    intro w hw
    obtain ⟨x,hx⟩ := mem_iUnion.mp (hi hw.1)
    obtain ⟨y,hy⟩ := mem_iUnion.mp (hj hw.2)
    exact mem_iUnion.mpr ⟨(x,y),hx,hy⟩
  let D := dyadicPower μ (min (2*s) 1)
  have hB (l : Fin 3 × Fin 3) : μ (B l) ≤
      D * ((2 * ENNReal.ofReal t) * (2 * ENNReal.ofReal u)) := by
    have hlen : scaleWidth (I l.1).1 ≤ min (2*s) 1 :=
      le_min (by linarith [(hI l.1).2, ht.2.1]) (scaleWidth_le_one _)
    refine (oriented_dyadic_mass μ j _ (J l.2) hlen).trans
      (mul_le_mul' le_rfl (mul_le_mul' ?_ ?_))
    · simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        using ENNReal.ofReal_le_ofReal (hI l.1).2.le
    · simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        using ENNReal.ofReal_le_ofReal (hJ l.2).2.le
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => hB i)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  unfold D
  push_cast
  ring

end
end PolydiscLean
