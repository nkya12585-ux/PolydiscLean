import PolydiscLean.TreeTorus
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {D : ℕ}

def treeMeasure (B K : ℕ) (t : ℝ) (c : Digit D → ℂ) : Measure (Fin 2 → ℂ) :=
  ENNReal.ofReal ((2 : ℝ)⁻¹ ^ K) • ∑ i ∈ range (2 ^ K),
    (haar2.withDensity (fun z => ENNReal.ofReal ‖weight B K i c z‖)).map (treeTorus B K t i)

theorem treeMeasure_integral (B K : ℕ) (t : ℝ) (c : Digit D → ℂ)
    (g : (Fin 2 → ℂ) → ℝ) (hg : Continuous g) (hn : ∀ w, 0 ≤ g w) :
    (∫⁻ w, ENNReal.ofReal (g w) ∂treeMeasure B K t c) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ range (2 ^ K),
        ∫ z, ‖weight B K i c z‖ * g (treeTorus B K t i z) ∂haar2) := by
  rw [treeMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_finsetSum_measure,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      integral_nonneg fun z => mul_nonneg (norm_nonneg _) (hn _))]
  congr 1
  apply sum_congr rfl
  intro i _
  have hw : Continuous (weight B K i c) := cont_variable B K i (fun _ => c)
  have hx := treeTorus_continuous B K t i
  have hm := (hg.comp hx).measurable.ennreal_ofReal
  erw [lintegral_map hg.measurable.ennreal_ofReal hx.measurable,
    lintegral_withDensity_eq_lintegral_mul haar2 hw.norm.measurable.ennreal_ofReal hm,
    ofReal_integral_eq_lintegral_ofReal ((hw.norm.mul (hg.comp hx)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall fun z => mul_nonneg (norm_nonneg _) (hn _))]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul (norm_nonneg _)).symm

theorem treeMeasure_prob {B : ℕ} (hB : 2*D+2 ≤ B) (K : ℕ) (t : ℝ)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ)) :
    IsProbabilityMeasure (treeMeasure B K t c) := by
  have h (i : ℕ) : (∫ z, ‖weight B K i c z‖ ∂haar2) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one]
    simp_rw [← weight_eq_norm_real K i c hF]
    exact normalized hB K i c hc
  have he := treeMeasure_integral B K t c (fun _ => 1) continuous_const (fun _ => zero_le_one)
  simp only [mul_one,h,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_pow,inv_mul_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num),one_pow,ENNReal.ofReal_one,
    lintegral_const,one_mul] at he
  exact ⟨he⟩

theorem treeMeasure_ae {B K : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 < t)
    (c : Digit D → ℂ) :
    ∀ᵐ w ∂treeMeasure B K t c, ∃ i ∈ range (2^K), ∃ z : Torus2, w = treeTorus B K t i z ∧
      w ∈ polydisc 2 := by
  let S := ⋃ i ∈ range (2^K), Set.range (treeTorus B K t i)
  have hs : MeasurableSet S := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    (isCompact_range (treeTorus_continuous B K t i)).measurableSet
  suffices h : ∀ᵐ w ∂treeMeasure B K t c, w ∈ S by
    filter_upwards [h] with w hw
    obtain ⟨i,hi,z,rfl⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨i,hi,z,rfl,treeTorus_mem hB ht i z⟩
  rw [ae_iff]
  change treeMeasure B K t c (Sᶜ) = 0
  rw [← lintegral_indicator_one hs.compl,treeMeasure,lintegral_smul_measure,lintegral_finsetSum_measure]
  suffices h : ∀ i ∈ range (2^K), (∫⁻ w, (Sᶜ).indicator (fun _ => (1 : ℝ≥0∞)) w
      ∂(haar2.withDensity (fun z => ENNReal.ofReal ‖weight B K i c z‖)).map (treeTorus B K t i)) = 0 by
    erw [sum_eq_zero h,smul_zero]
  intro i hi
  rw [lintegral_map (measurable_const.indicator hs.compl) (treeTorus_continuous B K t i).measurable]
  refine (lintegral_congr fun z => Set.indicator_of_notMem
    (show treeTorus B K t i z ∉ Sᶜ from fun hn => hn (Set.mem_iUnion₂.mpr ⟨i,hi,z,rfl⟩)) _).trans
    lintegral_zero

end
end PolydiscLean

