import PolydiscLean.RectangleTail

open MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def discKernelPower (b z : ℂ) : ℝ :=
  (1 - ‖b‖ ^ 2) / ‖1 - conj b * z‖ ^ 2

def normalizedBidiscKernel (b w : Fin 2 → ℂ) : ℂ :=
  ∏ j, (Real.sqrt (1 - ‖b j‖^2) : ℂ) / (1 - conj (b j) * w j)

def kernelTest (μ : Measure (Fin 2 → ℂ)) (b : Fin 2 → ℂ) :=
  ∫⁻ w, ‖normalizedBidiscKernel b w‖ₑ ^ 2 ∂μ

theorem kernel_nonneg {b : ℂ} (hb : ‖b‖ < 1) (z : ℂ) : 0 ≤ discKernelPower b z :=
  div_nonneg (by nlinarith [norm_nonneg b]) (sq_nonneg _)

theorem kernel_product {b : Fin 2 → ℂ} (hb : b ∈ polydisc 2) (w : Fin 2 → ℂ) :
    ‖normalizedBidiscKernel b w‖ₑ ^ 2 =
      ENNReal.ofReal (discKernelPower (b 0) (w 0)) * ENNReal.ofReal (discKernelPower (b 1) (w 1)) := by
  have h (j : Fin 2) : ‖(Real.sqrt (1 - ‖b j‖^2) : ℂ) / (1 - conj (b j) * w j)‖ ^ 2 =
      discKernelPower (b j) (w j) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by nlinarith [hb j, norm_nonneg (b j)])]
    rfl
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), normalizedBidiscKernel,
    Fin.prod_univ_two, norm_mul, mul_pow, h, h, ENNReal.ofReal_mul (kernel_nonneg (hb 0) _)]

def kernelFloor : ℝ := (1 / (1 + (1 + Real.pi))) ^ 2

theorem kernelFloor_pos : 0 < kernelFloor := by unfold kernelFloor; positivity

theorem kernel_window_lower {a t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : z ∈ discWindow a t) :
    kernelFloor ≤ t * discKernelPower (windowNode t (boundaryPoint (a : Circle1))) z := by
  have hξ := norm_boundaryPoint (a : Circle1)
  have hpeak := peak_lower ht ht1 (by positivity : 0 < 1 + Real.pi) hξ
    (discWindow_depth ht1 hz).2 (discWindow_chord ht1 hz) 1
  rw [pow_one,windowPeak,pow_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht] at hpeak
  refine (pow_le_pow_left₀ (by positivity) hpeak 2).trans ?_
  rw [div_pow,discKernelPower,node_norm ht1 hξ,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg ht.le (show 0 ≤ t-t^2 by nlinarith)])
    (sq_nonneg _)

def kernelWidth (t : ℝ) (k : ℕ) := min ((2:ℝ)^k*t) 1

theorem kernelWidth_bounds {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 < kernelWidth t k ∧ kernelWidth t k ≤ 1 :=
  ⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩

theorem kernel_window_upper {a t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ k : ℕ, z ∈ discWindow a (kernelWidth t k) ∧
      discKernelPower (windowNode t (boundaryPoint (a : Circle1))) z * kernelWidth t k ≤
        72 * (2:ℝ)⁻¹ ^ k := by
  obtain ⟨k,hx,hd,hp⟩ := select_enlarged_peak (x := discAngle z) (a := a) ht ht1
    (norm_nonneg z) hz 1
  rw [disc_polar_reconstruction,windowPeak,pow_one,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,pow_one] at hp
  refine ⟨k,?_,?_⟩
  · have hk := (kernelWidth_bounds ht k).2
    rw [mem_discWindow_iff hk hz]
    change (discAngle z : Circle1) ∈ expandedArc a (kernelWidth t k) 1 ∧
      1-‖z‖ ≤ min (1 * kernelWidth t k) 1
    simp only [expandedArc,one_mul,min_eq_left hk]
    exact ⟨hx,hd⟩
  · have hξ := norm_boundaryPoint (a : Circle1)
    have hn : 0 ≤ discKernelPower (windowNode t (boundaryPoint (a : Circle1))) z :=
      kernel_nonneg (by rw [node_norm ht1 hξ]; linarith) _
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans ?_
    have hs := pow_le_pow_left₀ (by positivity) hp 2
    rw [div_pow,div_pow] at hs
    rw [discKernelPower,node_norm ht1 hξ]
    change (1 - (1-t)^2) / ‖windowDenom t (boundaryPoint (a : Circle1)) z‖^2 * (2^k*t) ≤ _
    calc
      _ ≤ 2 * (2:ℝ)^k * (t^2 / ‖windowDenom t (boundaryPoint (a : Circle1)) z‖^2) := by
        rw [div_mul_eq_mul_div,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^k by positivity) (pow_nonneg ht.le 3)]
      _ ≤ 2 * (2:ℝ)^k * (6^2 / ((2:ℝ)^k)^2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [inv_pow]; field_simp; ring

end
end PolydiscLean
