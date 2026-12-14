import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
import PolydiscLean.Counterexample.PathFrequency
open AddCircle MeasureTheory MeasureTheory.Measure
namespace PolydiscLean
abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Torus2 := Circle1 × Circle1
noncomputable abbrev haar1 : Measure Circle1 := haarAddCircle
noncomputable abbrev haar2 : Measure Torus2 := haar1.prod haar1
noncomputable def char2 (a b : ℤ) (z : Torus2) : ℂ := fourier a z.1 * fourier b z.2

theorem haar_zero {n : ℤ} (h : n ≠ 0) :
    ∫ x : Circle1, fourier n x ∂haar1 = 0 := by
  exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
    (fourier_add_half_inv_index h (show (0:ℝ) < 1 by norm_num))

theorem haar_char2 {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∫ z, char2 a b z ∂haar2 = 0 := by
  unfold char2 haar2
  rw [integral_prod_mul (fun x : Circle1 => fourier a x) (fun y : Circle1 => fourier b y)]
  rcases h with h|h
  · rw [haar_zero h,zero_mul]
  · rw [haar_zero h,mul_zero]

theorem path_integral_zero {B D : ℕ} (h : 2*D+2 ≤ B) (K i : ℕ) (n : ℕ → ℤ)
    (hb : ∀ j, |n j| ≤ (D:ℤ)) (a b : ℤ) (ha : 0 < a) (hc : 0 ≤ b) :
    ∫ z, char2 (wave (pathFreq B K i) n K - a)
      (-wave (pathFreq B K (2^K-1-i)) n K - b) z ∂haar2 = 0 := by
  apply haar_char2
  by_contra! bad
  have z := path_no_diagonal h K i n hb (by omega) (by omega)
  have e : wave (pathFreq B K i) n K = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [z j (Finset.mem_range.mp hj),zero_mul]
  omega
theorem char2_mul (a b c d : ℤ) (z : Torus2) :
    char2 a b z * char2 c d z = char2 (a+c) (b+d) z := by
  simp only [char2, fourier_add]
  ring

theorem char2_cont (a b : ℤ) : Continuous (char2 a b) :=
  ((fourier a).continuous.comp continuous_fst).mul ((fourier b).continuous.comp continuous_snd)

theorem char2_origin : ∫ z, char2 0 0 z ∂haar2 = 1 := by
  simp only [char2, fourier_zero, one_mul]
  simp

end PolydiscLean
