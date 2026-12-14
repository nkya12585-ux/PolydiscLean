import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory Finset
open scoped ENNReal

namespace PolydiscLean
noncomputable section
def powerIntegralNorm {X : Type*} [MeasurableSpace X] (μ : Measure X) (q : ℝ)
    (f : X → ℝ≥0∞) := (∫⁻ x, f x ^ q ∂μ) ^ (1/q)

theorem powerIntegralNorm_finset {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) {q : ℝ} (hq : 1 ≤ q) (f : I → X → ℝ≥0∞)
    (s : Finset I) (hm : ∀ i, Measurable (f i)) :
    powerIntegralNorm μ q (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, powerIntegralNorm μ q (f i) := by
  classical
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one hq
  induction s using Finset.induction_on with
  | empty => simp [powerIntegralNorm, hq₀]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (ENNReal.lintegral_Lp_add_le (hm i).aemeasurable
      (Finset.measurable_sum s (fun j _ => hm j)).aemeasurable hq).trans (add_le_add le_rfl ih)

theorem powerIntegralNorm_tsum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {q : ℝ} (hq : 1 ≤ q) (f : ℕ → X → ℝ≥0∞)
    (hm : ∀ i, Measurable (f i)) :
    powerIntegralNorm μ q (fun x => ∑' i, f i x) ≤ ∑' i, powerIntegralNorm μ q (f i) := by
  have hq₀ : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let F := fun n x => ∑ i ∈ range n, f i x
  have e (x : X) : (∑' i, f i x)^q = ⨆ n, (F n x)^q := by
    rw [ENNReal.tsum_eq_iSup_nat,ENNReal.iSup_rpow_of_pos hq₀]
  unfold powerIntegralNorm
  simp_rw [e]
  rw [lintegral_iSup (fun n => (Finset.measurable_sum _ (fun i _ => hm i)).pow_const q)
    (show Monotone (fun n x => F n x ^ q) from fun _ _ h x =>
      ENNReal.rpow_le_rpow (sum_le_sum_of_subset (range_subset_range.mpr h)) hq₀.le)]
  rw [ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq₀)]
  apply iSup_le
  intro n
  exact (powerIntegralNorm_finset μ hq f (range n) hm).trans (sum_le_tsum _)

theorem rPower_integral_triangle {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p r : ℝ} (hr : 0 < r) (hrp : r ≤ p)
    (f : X → ℝ≥0∞) (g : ℕ → X → ℝ≥0∞)
    (hm : ∀ k, Measurable (g k))
    (h : ∀ᵐ x ∂μ, f x ^ r ≤ ∑' k, g k x ^ r) :
    (∫⁻ x, f x ^ p ∂μ) ^ (r/p) ≤ ∑' k, (∫⁻ x, g k x ^ p ∂μ) ^ (r/p) := by
  have hpr : 1 ≤ p/r := (one_le_div hr).mpr hrp
  have hp : 0 < p := hr.trans_le hrp
  have e : r*(p/r) = p := by field_simp
  have e' : 1/(p/r) = r/p := by field_simp
  have b := powerIntegralNorm_tsum μ hpr (fun k x => g k x^r) (fun k => (hm k).pow_const r)
  have a : powerIntegralNorm μ (p/r) (fun x => f x^r) ≤
      powerIntegralNorm μ (p/r) (fun x => ∑' k, g k x^r) :=
    ENNReal.rpow_le_rpow (lintegral_mono_ae (h.mono (fun _ hx => ENNReal.rpow_le_rpow hx (by positivity))))
      (by positivity)
  simpa only [powerIntegralNorm,← ENNReal.rpow_mul,e,e'] using a.trans b

theorem rpow_tsum_le_tsum_rpow {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (f : ℕ → ℝ≥0∞) : (∑' n, f n)^r ≤ ∑' n, (f n)^r := by
  rw [ENNReal.tsum_eq_iSup_nat (f := f),ENNReal.iSup_rpow_of_pos hr]
  apply iSup_le
  intro n
  have fin : ∀ s : Finset ℕ, (∑ i ∈ s, f i)^r ≤ ∑ i ∈ s, (f i)^r := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos hr]
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr.le hr1).trans (add_le_add le_rfl ih)
  exact (fin (range n)).trans (sum_le_tsum _)

theorem window_weighted_majorant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ≤ p)
    (H : X → ℝ≥0∞) (F : ℕ → X → ℝ≥0∞) (w b : ℕ → ℝ≥0∞)
    (hw : ∀ k, w k ≠ ∞) (hm : ∀ k, Measurable (F k))
    (h : ∀ᵐ x ∂μ, H x ≤ ∑' k, w k * F k x)
    (hb : ∀ k, (∫⁻ x, F k x ^ p ∂μ) ^ (r/p) ≤ b k) :
    (∫⁻ x, H x ^ p ∂μ) ^ (r/p) ≤ ∑' k, (w k)^r * b k := by
  have h' : ∀ᵐ x ∂μ, H x ^ r ≤ ∑' k, (w k * F k x)^r :=
    h.mono fun x hx => (ENNReal.rpow_le_rpow hx hr.le).trans
      (rpow_tsum_le_tsum_rpow hr hr1 _)
  apply (rPower_integral_triangle μ hr hrp H (fun k x => w k * F k x)
    (fun k => measurable_const.mul (hm k)) h').trans
  apply ENNReal.tsum_le_tsum
  intro k
  have hp : 0 < p := hr.trans_le hrp
  have e : p * (r/p) = r := by field_simp
  simp only [ENNReal.mul_rpow_of_nonneg (w k) (F k _) hp.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le (hw k)),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,e]
  exact mul_le_mul' le_rfl (hb k)

end
end PolydiscLean
