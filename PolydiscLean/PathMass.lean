import PolydiscLean.PathEvent
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
namespace PhaseProfile
variable (P : PhaseProfile)

def goodPath (B K i : ℕ) := {z : Torus2 | (1:ℝ)/2 ≤ ‖weight B K i P.c z‖ / 2^K}

theorem goodPath_compact (B K i : ℕ) : IsCompact (P.goodPath B K i) := by
  have hw : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
  exact (isClosed_le continuous_const (hw.norm.div_const _)).isCompact

def goodTori (B K : ℕ) (t : ℝ) :=
  ⋃ i ∈ Finset.range (2^K), treeTorus B K t i '' P.goodPath B K i

theorem goodTori_compact (B K : ℕ) (t : ℝ) : IsCompact (P.goodTori B K t) :=
  (Finset.range (2^K)).finite_toSet.isCompact_biUnion fun i _ =>
    (P.goodPath_compact B K i).image (treeTorus_continuous B K t i)

theorem goodPath_mass {B K : ℕ} (hb : 2*P.D+2 ≤ B) (hk : (99:ℝ)/100 < P.moment ^ K)
    (i : ℕ) :
    (9:ℝ)/10 ≤ ∫ z in P.goodPath B K i, ‖weight B K i P.c z‖ ∂haar2 := by
  let W := fun z => ‖weight B K i P.c z‖
  have hw : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
  have hc : Continuous W := hw.norm
  have hi := hc.integrable_of_hasCompactSupport (μ := haar2) (HasCompactSupport.of_compactSpace _)
  have hd : Integrable (fun z => W z * (1 - W z / 2^K)) haar2 :=
    (hc.mul (continuous_const.sub (hc.div_const _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ z, W z - 2 * (W z * (1-W z/2^K)) ∂haar2) ≤
      ∫ z in P.goodPath B K i, W z ∂haar2 := by
    have hs := (P.goodPath_compact B K i).measurableSet
    rw [← integral_indicator hs]
    refine integral_mono (hi.sub (hd.const_mul _)) (hi.indicator hs) fun z => ?_
    have hw0 : 0 ≤ W z := norm_nonneg _
    by_cases hz : z ∈ P.goodPath B K i
    · rw [indicator_of_mem hz]
      have hw1 : W z / 2^K ≤ 1 := div_le_one_of_le₀ (treeWeight_le B K i P.c P.bound z)
        (by positivity)
      nlinarith
    · rw [indicator_of_notMem hz]
      have hw1 : W z / 2^K < 1/2 := lt_of_not_ge hz
      nlinarith
  refine le_trans ?_ h
  erw [integral_sub hi (hd.const_mul 2),integral_const_mul,P.path_mean hb,P.path_weight_deficit hb]
  linarith

theorem goodTori_mass {B K : ℕ} (hb : 2*P.D+2 ≤ B) (hk : (99:ℝ)/100 < P.moment ^ K)
    (t : ℝ) :
    ENNReal.ofReal (9/10) ≤ treeMeasure B K t P.c (P.goodTori B K t) := by
  have hs := (P.goodTori_compact B K t).measurableSet
  rw [← lintegral_indicator_one hs,treeMeasure,lintegral_smul_measure,smul_eq_mul,
    lintegral_finsetSum_measure]
  have he : ENNReal.ofReal (9/10) =
      ENNReal.ofReal ((2:ℝ)⁻¹ ^ K) * ∑ _ ∈ Finset.range (2^K), ENNReal.ofReal (9/10) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by norm_num),
      ← ENNReal.ofReal_mul (by positivity),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]
  refine he.trans_le (mul_le_mul' le_rfl (sum_le_sum ?_))
  intro i hi
  have hw : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
  have hg := (P.goodPath_compact B K i).measurableSet
  have hx := (treeTorus_continuous B K t i).measurable
  have hm : Measurable ((P.goodTori B K t).indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hs
  refine (ENNReal.ofReal_le_ofReal (P.goodPath_mass hb hk i)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal
    ((hw.norm.integrable_of_hasCompactSupport (μ := haar2)
      (HasCompactSupport.of_compactSpace _)).restrict)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _),
    ← lintegral_indicator hg]
  erw [lintegral_map hm hx,lintegral_withDensity_eq_lintegral_mul haar2
    hw.norm.measurable.ennreal_ofReal (hm.comp hx)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ P.goodPath B K i
  · have h : treeTorus B K t i z ∈ P.goodTori B K t :=
      mem_iUnion₂.mpr ⟨i,hi,z,hz,rfl⟩
    simp only [indicator_of_mem hz,Pi.mul_apply,Function.comp_apply,indicator_of_mem h,mul_one] <;> exact le_rfl
  · rw [indicator_of_notMem hz]
    exact zero_le

end PhaseProfile
end
end PolydiscLean

