import PolydiscLean.CircleAverageMax
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem peak_boundary_maximal (f : Circle1 → ℂ) (hf : Measurable f)
    (a : ℝ) {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1)
    (hx' : dist (x : Circle1) (a : Circle1) ≤ t/2) :
    (∫⁻ u, ‖windowPeak t (boundaryPoint (a : Circle1)) (boundaryPoint u) 2‖ₑ *
      ‖f u‖ₑ ∂haar1) ≤
        (2 * ∑' k, kernelWeight k) * ENNReal.ofReal t * centeredMax (cutLift f) x := by
  let A := fun k => expandedArc a (kernelWidth t k) 1
  let C := fun k : ℕ => ENNReal.ofReal ((6/(2:ℝ)^k)^2)
  let M := centeredMax (cutLift f) x
  let F := fun k => (A k).indicator (fun u => C k * ‖f u‖ₑ)
  have hm (k) : MeasurableSet (A k) := measurable_expandedArc _ _ _
  have hF (k) : AEMeasurable (F k) haar1 :=
    ((measurable_const.mul hf.eNorm).indicator (hm k)).aemeasurable
  have hC (k : ℕ) : C k * ENNReal.ofReal (4 * ((2:ℝ)^k*t)) =
      2 * kernelWeight k * ENNReal.ofReal t := by
    have h : (6/(2:ℝ)^k)^2 * (4 * ((2:ℝ)^k*t)) = 2 * (72 * (2:ℝ)⁻¹ ^ k) * t := by
      rw [inv_pow]; field_simp; ring
    unfold C kernelWeight
    rw [← ENNReal.ofReal_mul (by positivity),h,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 72),
      ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hB (k : ℕ) : (∫⁻ u, F k u ∂haar1) ≤ 2 * kernelWeight k * ENNReal.ofReal t * M := by
    obtain ⟨h0,h1⟩ := kernelWidth_bounds ht k
    have htk : t ≤ kernelWidth t k := le_min
      (le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two)) ht1
    have h := circle_average_maximal f hf a h0 h1 hx (hx'.trans (by linarith))
    unfold F
    rw [lintegral_indicator (hm k),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hC,
      mul_assoc (C k)]
    exact mul_le_mul' le_rfl (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) le_rfl))
  refine le_trans (b := ∫⁻ u, ∑' k, F k u ∂haar1) (lintegral_mono ?_) ?_
  · intro u
    obtain ⟨y,_,rfl⟩ := (show u ∈ ((↑) : ℝ → Circle1) '' Ioc 0 (0+1) by
      rw [AddCircle.coe_image_Ioc_eq]; trivial)
    obtain ⟨k,hk,_,hp⟩ := select_enlarged_peak (x := y) (a := a) ht ht1 zero_le_one le_rfl 2
    rw [Complex.ofReal_one, one_mul] at hp
    have hu : (y:Circle1) ∈ A k := by
      simp only [A,expandedArc,one_mul,min_eq_left (kernelWidth_bounds ht k).2]
      exact hk
    refine le_trans ?_ (le_tsum (fun k => F k (y:Circle1)) k)
    unfold F
    dsimp only
    rw [indicator_of_mem hu,← ofReal_norm (windowPeak t (boundaryPoint (a:Circle1)) (boundaryPoint (y:Circle1)) 2)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hp) le_rfl
  · rw [lintegral_tsum hF]
    refine (ENNReal.tsum_le_tsum hB).trans_eq ?_
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]

end
end PolydiscLean


