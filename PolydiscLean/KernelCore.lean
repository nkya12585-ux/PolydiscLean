import PolydiscLean.KernelUpper
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate Topology
namespace PolydiscLean
noncomputable section

theorem discKernel_core {x z : ℂ} (hx : ‖x‖ < 1) {r : ℝ} (hr : r < 1) (hz : ‖z‖ ≤ r) :
    discKernelPower x z ≤ 2*(1-‖x‖) / (1-r)^2 := by
  have hl : 1-r ≤ ‖1 - conj x * z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (conj x * z)
    rw [norm_one,norm_mul,Complex.norm_conj] at h
    exact le_trans (sub_le_sub_left ((mul_le_of_le_one_left (norm_nonneg _) hx.le).trans hz) _) h
  unfold discKernelPower
  exact div_le_div₀ (by linarith) (by nlinarith [sq_nonneg (1-‖x‖)])
    (pow_pos (sub_pos.mpr hr) 2) (pow_le_pow_left₀ (sub_nonneg.mpr hr.le) hl 2)

theorem kernelTest_core (μ : Measure (Fin 2 → ℂ)) {b : Fin 2 → ℂ}
    (hb : b ∈ polydisc 2) {s r : ℝ} (hs : 1-s ≤ ‖b‖) (hr : r < 1) :
    kernelTest (μ.restrict (polydiscCore 2 r)) b ≤
      ENNReal.ofReal ((2*s / (1-r)^2) * (2 / (1-r)^2)) * μ univ := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖b i‖) Finset.univ_nonempty
  have hbj : ‖b‖ ≤ ‖b j‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => hj i (Finset.mem_univ _)
  have hsj : 1-‖b j‖ ≤ s := by linarith
  have hs0 : 0 < s := (sub_pos.mpr (hb j)).trans_le hsj
  unfold kernelTest
  refine le_trans ?_ (mul_le_mul' le_rfl (Measure.restrict_le_self (s := polydiscCore 2 r)
    (μ := μ) univ))
  rw [← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_polydiscCore 2 r)] with w hw
  rw [kernelProduct_oriented hb w j, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((discKernel_core (hb j) hr (hw j)).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))))
    (ENNReal.ofReal_le_ofReal ((discKernel_core (hb (j.succAbove 0)) hr (hw _)).trans
      (div_le_div_of_nonneg_right (by linarith [norm_nonneg (b (j.succAbove 0))]) (sq_nonneg _))))

theorem kernelTail_le_rectangleTail (μ : Measure (Fin 2 → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc 2) :
    kernelTail μ ≤ (∑' k, kernelWeight k)^2 * (4 * rectangleTail μ) := by
  let K := (∑' k, kernelWeight k)^2
  have hk : K ≠ ∞ := ENNReal.pow_ne_top kernelWeight_finite
  have hk0 : K ≠ 0 := by
    have hpos : 0 < kernelWeight 0 := by norm_num [kernelWeight]
    exact pow_ne_zero _ (hpos.trans_le (ENNReal.le_tsum (f := kernelWeight) 0)).ne'
  refine le_trans ?_ (mul_le_mul' (le_refl K) (rectangleTail_bounds μ).2.2.2)
  unfold collarRectangleLimit
  rw [ENNReal.mul_iInf_of_ne hk0 hk]
  refine le_iInf fun n => ?_
  let r := (radii n).val
  let ν := μ.restrict (polydiscCollar 2 r)
  let κ := μ.restrict (polydiscCore 2 r)
  let D := K * rectanglePower ν 1
  let E := fun s : ℝ => ENNReal.ofReal ((2*s / (1-r)^2) * (2 / (1-r)^2)) * μ univ
  have hc : Continuous E := by
    unfold E
    exact (ENNReal.continuous_mul_const (measure_ne_top _ _)).comp
      (ENNReal.continuous_ofReal.comp (by fun_prop))
  have ht : Tendsto (fun s => D + E s) (𝓝[>] (0:ℝ)) (𝓝 D) := by
    have h := (tendsto_const_nhds (x := D)).add
      ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa [E] using h
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (iInf_le (fun t : Ioi (0:ℝ) => kernelSup μ t.val) ⟨s,hs⟩).trans ?_
  refine iSup_le fun b => iSup_le fun hb => iSup_le fun hb' => ?_
  have he : kernelTest μ b = kernelTest ν b + kernelTest κ b := by
    unfold kernelTest ν κ
    rw [← lintegral_add_measure, restrict_polydiscCollar_add_core]
  rw [he]
  exact add_le_add (kernelTest_le_rectangle ν (ae_restrict_of_ae hμ) hb)
    (kernelTest_core μ hb hb' (radii n).property.2)

end
end PolydiscLean

