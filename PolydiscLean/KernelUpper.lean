import PolydiscLean.KernelLower
open MeasureTheory Set Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def kernelWeight (k : ℕ) : ℝ≥0∞ := 72 * ((2:ℝ≥0∞)⁻¹)^k

theorem kernelWeight_finite : (∑' k, kernelWeight k) ≠ ∞ := by
  unfold kernelWeight
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr
    (tsub_pos_of_lt (by norm_num : (2:ℝ≥0∞)⁻¹ < 1)).ne')

theorem kernel_layer {x z : ℂ} (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    ∃ k : ℕ, z ∈ discWindow (discAngle x) (kernelWidth (1-‖x‖) k) ∧
      ENNReal.ofReal (discKernelPower x z) ≤
        kernelWeight k / ENNReal.ofReal (kernelWidth (1-‖x‖) k) := by
  have ht := sub_pos.mpr hx
  obtain ⟨k,hk,h⟩ := kernel_window_upper (a := discAngle x) ht
    (sub_le_self _ (norm_nonneg x)) hz
  have he : windowNode (1-‖x‖) (boundaryPoint (discAngle x : Circle1)) = x := by
    rw [windowNode,sub_sub_cancel,disc_polar_reconstruction]
  rw [he] at h
  refine ⟨k,hk,?_⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr
    (kernelWidth_bounds ht k).1).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [← ENNReal.ofReal_mul (kernel_nonneg hx _)]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 72), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num [kernelWeight]

set_option maxHeartbeats 800000 in
theorem kernelTest_le_rectangle (μ : Measure (Fin 2 → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc 2) {b : Fin 2 → ℂ} (hb : b ∈ polydisc 2) :
    kernelTest μ b ≤ (∑' k, kernelWeight k)^2 * rectanglePower μ 1 := by
  let a := fun i => discAngle (b i)
  let t := fun i k => kernelWidth (1-‖b i‖) k
  have ht (i k) : 0 < t i k ∧ t i k ≤ 1 := kernelWidth_bounds (sub_pos.mpr (hb i)) k
  let S := fun k : ℕ × ℕ => bidiscBox 0 (a 0) (t 0 k.1) (a 1) (t 1 k.2)
  let V := fun k : ℕ × ℕ => ENNReal.ofReal (t 0 k.1) * ENNReal.ofReal (t 1 k.2)
  let W := fun k : ℕ × ℕ => kernelWeight k.1 * kernelWeight k.2
  let F := fun k => (S k).indicator (fun _ => W k / V k)
  have hm (k) : MeasurableSet (S k) := bidiscBox_measurable _ _ _ _ _
  have hf (k) : AEMeasurable (F k) μ := (measurable_const.indicator (hm k)).aemeasurable
  have he (k) : (∫⁻ w, F k w ∂μ) ≤ W k * rectanglePower μ 1 := by
    unfold F
    rw [lintegral_indicator (hm k),lintegral_const,Measure.restrict_apply_univ]
    have hv : V k ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (ht _ _).1).ne'
      (ENNReal.ofReal_pos.mpr (ht _ _).1).ne'
    have hs : μ (S k) ≤ rectanglePower μ 1 * V k :=
      bidiscBox_mass μ 0 _ _ ⟨(ht _ _).1,(ht _ _).2,(ht _ _).2⟩ (ht _ _)
    refine (mul_le_mul' le_rfl hs).trans_eq ?_
    rw [mul_comm (rectanglePower μ 1),← mul_assoc,
      ENNReal.div_mul_cancel hv (by unfold V; finiteness)]
  unfold kernelTest
  refine le_trans (b := ∫⁻ w, ∑' k, F k w ∂μ) (lintegral_mono_ae ?_) ?_
  · filter_upwards [hμ] with w hw
    obtain ⟨l,hl,h1⟩ := kernel_layer (hb 0) (hw 0)
    obtain ⟨r,hr,h2⟩ := kernel_layer (hb 1) (hw 1)
    have hs : w ∈ S (l,r) := ⟨hl,hr⟩
    refine le_trans ?_ (ENNReal.le_tsum (f := fun k => F k w) (l,r))
    unfold F
    rw [indicator_of_mem hs, kernel_product hb]
    exact (mul_le_mul' h1 h2).trans_eq (by simp only [W,V,t,div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]; ac_rfl)
  · rw [lintegral_tsum hf]
    refine (ENNReal.tsum_le_tsum he).trans_eq ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_prod']
    simp only [W, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,sq]

end
end PolydiscLean
