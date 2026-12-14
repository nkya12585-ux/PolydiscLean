import PolydiscLean.FamilySeparation
import PolydiscLean.SeparationEnergy

open MeasureTheory Finset
open scoped ENNReal

namespace PolydiscLean
noncomputable section

open Classical in
theorem union_indicator_energy {X ι : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) (E : ι → Set X) (f : X → ℂ) (g : ι → X → ℂ) (K : ℝ≥0∞)
    (hK : K ≠ ∞) (hg : ∀ i, AEMeasurable (fun z => ‖g i z‖ₑ^2) μ)
    (h : ∀ᵐ z ∂μ, ∀ i, z ∈ E i → ‖f z‖ₑ^2 ≤ K * ‖g i z‖ₑ^2) :
    squareEnergy μ ((⋃ i, E i).indicator f) ≤ K * familyEnergy μ g := by
  simp only [squareEnergy, familyEnergy]
  rw [← lintegral_finsetSum' _ (fun i _ => hg i), ← lintegral_const_mul' _ _ hK]
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  by_cases he : z ∈ ⋃ i, E i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i,hi⟩)]
    exact (hz i hi).trans (mul_le_mul' le_rfl (single_le_sum (f := fun j => ‖g j z‖ₑ^2) (fun _ _ => zero_le) (mem_univ i)))
  · rw [Set.indicator_of_notMem he,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

open Classical in
theorem union_indicator_area {Y X ι : Type*} [Fintype ι]
    [MeasurableSpace Y] [MeasurableSpace X] (ν : Measure Y) (μ : Y → Measure X)
    (E : Y → ι → Set X) (f : Y → X → ℂ) (g : Y → ι → X → ℂ)
    {p : ℝ} (hp : 0 < p) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hg : ∀ y i, AEMeasurable (fun z => ‖g y i z‖ₑ^2) (μ y))
    (h : ∀ᵐ y ∂ν, ∀ᵐ z ∂μ y, ∀ i, z ∈ E y i → ‖f y z‖ₑ^2 ≤ K * ‖g y i z‖ₑ^2) :
    (∫⁻ y, squareEnergy (μ y) ((⋃ i, E y i).indicator (f y)) ^ (p/2) ∂ν) ≤
      K^(p/2) * familyAreaPower ν μ p g := by
  unfold familyAreaPower
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK)]
  apply lintegral_mono_ae
  filter_upwards [h] with y hy
  have e := ENNReal.rpow_le_rpow
    (union_indicator_energy (μ y) (E y) (f y) (g y) K hK (hg y) hy)
    (show 0 ≤ p/2 by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at e

theorem cell_scaled_sample {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} {u z v a : ℂ}
    (hz : dist u z ≤ t/32) (hf : DifferentiableOn ℂ f (Metric.closedBall z (t/8)))
    (ha : ‖a‖^2 = ∫ w in Metric.ball z (t/8), ‖f w‖^2 ∂areaMeasure) :
    ‖f u * v‖ₑ^2 ≤ 256 * ‖(v * a)/(t:ℂ)‖ₑ^2 := by
  have h := cell_point_chain (v := v) ht hz hf
  rw [← ha] at h
  have e : ‖(v*a)/(t:ℂ)‖^2 = (‖v‖^2*‖a‖^2)/t^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_pow,norm_mul,mul_pow]
  have q : ‖f u * v‖^2 ≤ 256 * ‖(v*a)/(t:ℂ)‖^2 := by
    rw [e]
    calc
      _ ≤ _ := h
      _ = _ := by ring
  have r := ENNReal.ofReal_le_ofReal q
  rwa [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm,ofReal_norm] at r

open Classical in
theorem cell_union_area {Y ι : Type*} [Fintype ι] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure ℂ) {p : ℝ} (hp : 0 < p)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (center : ι → ℂ)
    (E : Y → ι → Set ℂ) (u v : Y → ℂ → ℂ) (P : Y → ℂ → ℂ → ℂ)
    (a : Y → ι → ℂ → ℂ)
    (ha : ∀ᵐ y ∂ν, ∀ᵐ z ∂μ y, ∀ i, z ∈ E y i →
      dist (u y z) (center i) ≤ t i / 32 ∧
      DifferentiableOn ℂ (P y z) (Metric.closedBall (center i) (t i/8)) ∧
      ‖a y i z‖^2 = ∫ w in Metric.ball (center i) (t i/8), ‖P y z w‖^2 ∂areaMeasure)
    (hg : ∀ y i, AEMeasurable (fun z => ‖(E y i).indicator
      (fun w => v y w * a y i w / (t i : ℂ)) z‖ₑ^2) (μ y)) :
    (∫⁻ y, squareEnergy (μ y) ((⋃ i, E y i).indicator
      (fun z => P y z (u y z) * v y z)) ^ (p/2) ∂ν) ≤
      (256:ℝ≥0∞)^(p/2) * familyAreaPower ν μ p
        (fun y i => (E y i).indicator (fun z => v y z * a y i z / (t i : ℂ))) := by
  apply union_indicator_area ν μ E _ _ hp 256 (by finiteness) hg
  filter_upwards [ha] with y hy
  filter_upwards [hy] with z hz
  intro i hi
  rw [Set.indicator_of_mem hi]
  obtain ⟨hb,hP,hN⟩ := hz i hi
  exact cell_scaled_sample (ht i) hb hP hN

theorem cell_scaled_vector_sample {J : Type*} [Fintype J]
    {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ} {u z v : ℂ} (a : J → ℂ)
    (hz : dist u z ≤ t/32) (hf : DifferentiableOn ℂ f (Metric.closedBall z (t/8)))
    (ha : ∑ j, ‖a j‖^2 = ∫ w in Metric.ball z (t/8), ‖f w‖^2 ∂areaMeasure) :
    ‖f u * v‖ₑ^2 ≤ 256 * ∑ j, ‖(v * a j)/(t:ℂ)‖ₑ^2 := by
  have h := cell_point_chain (v := v) ht hz hf
  rw [← ha] at h
  have e (j : J) : ‖(v*a j)/(t:ℂ)‖^2 = (‖v‖^2/t^2)*‖a j‖^2 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_pow,norm_mul,mul_pow]
    ring
  have q : ‖f u * v‖^2 ≤ 256 * ∑ j, ‖(v*a j)/(t:ℂ)‖^2 := by
    simp_rw [e]
    rw [← mul_sum]
    exact h.trans_eq (by ring)
  have r := ENNReal.ofReal_le_ofReal q
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at r
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using r

open Classical in
theorem union_vector_energy {X ι J : Type*} [Fintype ι] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) (E : ι → Set X) (f : X → ℂ) (g : ι × J → X → ℂ) (K : ℝ≥0∞)
    (hK : K ≠ ∞) (hg : ∀ i, AEMeasurable (fun z => ‖g i z‖ₑ^2) μ)
    (h : ∀ᵐ z ∂μ, ∀ i, z ∈ E i → ‖f z‖ₑ^2 ≤ K * ∑ j, ‖g (i,j) z‖ₑ^2) :
    squareEnergy μ ((⋃ i, E i).indicator f) ≤ K * familyEnergy μ g := by
  simp only [squareEnergy, familyEnergy]
  rw [← lintegral_finsetSum' _ (fun i _ => hg i), ← lintegral_const_mul' _ _ hK]
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  by_cases he : z ∈ ⋃ i, E i
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
    rw [Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨i,hi⟩), Fintype.sum_prod_type]
    exact (hz i hi).trans (mul_le_mul' le_rfl
      (single_le_sum (f := fun i => ∑ j, ‖g (i,j) z‖ₑ^2) (fun _ _ => zero_le) (mem_univ i)))
  · rw [Set.indicator_of_notMem he,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

open Classical in
theorem cell_union_vector_area {Y ι J : Type*} [Fintype ι] [Fintype J] [MeasurableSpace Y]
    (ν : Measure Y) (μ : Y → Measure ℂ) {p : ℝ} (hp : 0 < p)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i) (center : ι → ℂ)
    (E : Y → ι → Set ℂ) (u v : Y → ℂ → ℂ) (P : Y → ℂ → ℂ → ℂ)
    (a : Y → ι × J → ℂ → ℂ)
    (ha : ∀ᵐ y ∂ν, ∀ᵐ z ∂μ y, ∀ i, z ∈ E y i →
      dist (u y z) (center i) ≤ t i / 32 ∧
      DifferentiableOn ℂ (P y z) (Metric.closedBall (center i) (t i/8)) ∧
      (∑ j, ‖a y (i,j) z‖^2) = ∫ w in Metric.ball (center i) (t i/8), ‖P y z w‖^2 ∂areaMeasure)
    (hg : ∀ y i, AEMeasurable (fun z => ‖(E y i.1).indicator
      (fun w => v y w * a y i w / (t i.1 : ℂ)) z‖ₑ^2) (μ y)) :
    (∫⁻ y, squareEnergy (μ y) ((⋃ i, E y i).indicator
      (fun z => P y z (u y z) * v y z)) ^ (p/2) ∂ν) ≤
      (256:ℝ≥0∞)^(p/2) * familyAreaPower ν μ p
        (fun y i => (E y i.1).indicator (fun z => v y z * a y i z / (t i.1 : ℂ))) := by
  unfold familyAreaPower
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness))]
  apply lintegral_mono_ae
  filter_upwards [ha] with y hy
  have b := union_vector_energy (μ y) (E y) (fun z => P y z (u y z) * v y z)
    (fun i => (E y i.1).indicator (fun z => v y z * a y i z / (t i.1 : ℂ)))
    256 (by finiteness) (hg y) (by
      filter_upwards [hy] with z hz
      intro i hi
      simp only [Set.indicator_of_mem hi]
      obtain ⟨hb,hP,hN⟩ := hz i hi
      exact cell_scaled_vector_sample (ht i) (fun j => a y (i,j) z) hb hP hN)
  have e := ENNReal.rpow_le_rpow b (show 0 ≤ p/2 by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at e

end
end PolydiscLean
