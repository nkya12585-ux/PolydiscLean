import PolydiscLean.BidiscKernel
open MeasureTheory Set Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def kernelSup (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :=
  ⨆ b : Fin 2 → ℂ, ⨆ (_ : b ∈ polydisc 2), ⨆ (_ : 1-s ≤ ‖b‖), kernelTest μ b

def kernelTail (μ : Measure (Fin 2 → ℂ)) :=
  ⨅ s : Ioi (0:ℝ), kernelSup μ s.val

theorem kernelProduct_oriented {b : Fin 2 → ℂ} (hb : b ∈ polydisc 2)
    (w : Fin 2 → ℂ) (j : Fin 2) :
    ‖normalizedBidiscKernel b w‖ₑ ^ 2 =
      ENNReal.ofReal (discKernelPower (b j) (w j)) *
      ENNReal.ofReal (discKernelPower (b (j.succAbove 0)) (w (j.succAbove 0))) := by
  rw [kernel_product hb]
  fin_cases j
  · rfl
  · exact mul_comm _ _

theorem rectangle_le_kernelSup (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :
    rectanglePower μ s ≤ (ENNReal.ofReal kernelFloor ^ 2)⁻¹ * kernelSup μ s := by
  refine iSup_le fun j => iSup_le fun a => iSup_le fun t => iSup_le fun b =>
    iSup_le fun u => iSup_le fun ht => iSup_le fun hu => ?_
  let x := windowNode t (boundaryPoint (a : Circle1))
  let y := windowNode u (boundaryPoint (b : Circle1))
  let z : Fin 2 → ℂ := j.insertNth x (fun _ => y)
  have hx : z j = x := Fin.insertNth_apply_same (α := fun _ => ℂ) _ _ _
  have hy : z (j.succAbove 0) = y := Fin.insertNth_apply_succAbove (α := fun _ => ℂ) _ _ _ _
  have hxt : ‖x‖ = 1-t := node_norm ht.2.2 (norm_boundaryPoint _)
  have hyu : ‖y‖ = 1-u := node_norm hu.2 (norm_boundaryPoint _)
  have hz : z ∈ polydisc 2 := by
    intro i
    by_cases h : i = j
    · rw [h,hx,hxt]; linarith [ht.1]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    rw [Subsingleton.elim k 0,hy,hyu]
    linarith [hu.1]
  have hzs : 1-s ≤ ‖z‖ := by
    refine le_trans ?_ (norm_le_pi_norm z j)
    rw [hx,hxt]
    linarith [ht.2.1]
  have hK : kernelTest μ z ≤ kernelSup μ s :=
    le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le hzs le_rfl))
  let V := ENNReal.ofReal t * ENNReal.ofReal u
  let c := ENNReal.ofReal kernelFloor ^ 2
  have hlow : c * μ (bidiscBox j a t b u) ≤ V * kernelTest μ z := by
    unfold kernelTest
    rw [← Measure.restrict_apply_univ (μ := μ) (s := bidiscBox j a t b u), ← lintegral_const,
      ← lintegral_const_mul' _ _ (by unfold V; finiteness)]
    refine le_trans ?_ (setLIntegral_le_lintegral (bidiscBox j a t b u) _)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (bidiscBox_measurable j a t b u)] with w hw
    rw [kernelProduct_oriented hz w j,hx,hy]
    have h1 := ENNReal.ofReal_le_ofReal (kernel_window_lower ht.1 ht.2.2 hw.1)
    have h2 := ENNReal.ofReal_le_ofReal (kernel_window_lower hu.1 hu.2 hw.2)
    rw [ENNReal.ofReal_mul ht.1.le] at h1
    rw [ENNReal.ofReal_mul hu.1.le] at h2
    unfold c V x y
    rw [sq]
    exact (mul_le_mul' h1 h2).trans_eq (by ac_rfl)
  apply (ENNReal.div_le_iff (mul_ne_zero (ENNReal.ofReal_pos.mpr ht.1).ne'
    (ENNReal.ofReal_pos.mpr hu.1).ne') (by finiteness)).mpr
  have hc : c ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr kernelFloor_pos).ne'
  refine le_trans (b := c⁻¹ * (c * μ (bidiscBox j a t b u))) ?_ ?_
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hc (by unfold c; finiteness), one_mul]
  · refine (mul_le_mul' le_rfl (hlow.trans (mul_le_mul' le_rfl hK))).trans_eq ?_
    unfold c V
    ac_rfl

theorem rectangleTail_le_kernelTail (μ : Measure (Fin 2 → ℂ)) :
    rectangleTail μ ≤ (ENNReal.ofReal kernelFloor ^ 2)⁻¹ * kernelTail μ := by
  have hc := (ENNReal.ofReal_pos.mpr kernelFloor_pos).ne'
  unfold kernelTail
  rw [ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.mpr (by finiteness))
    (ENNReal.inv_ne_top.mpr (pow_ne_zero _ hc))]
  exact iInf_mono fun s => rectangle_le_kernelSup μ s.val

end
end PolydiscLean
