import PolydiscLean.WeightBox
import PolydiscLean.TreeMeasure
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem leaf_window {M : ℕ} (hm : 0 < M) {t a x : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hx : x ≤ 1) {z : Circle1} (hz : (treeRadius t M : ℂ) * boundaryPoint z ∈ discWindow a x) :
    z ∈ expandedArc a x 1 ∧ t/2 ≤ x*M := by
  obtain ⟨⟨u,r⟩,⟨hu,hr⟩,he⟩ := hz
  change (r:ℂ) * boundaryPoint u = (treeRadius t M : ℂ) * boundaryPoint z at he
  have h0 := (treeRadius_range ht hm).1
  have hr0 : 0 ≤ r := (sub_nonneg.mpr hx).trans hr.1
  have he' := congrArg norm he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0,
    abs_of_pos h0,show ‖boundaryPoint u‖ = 1 from Circle.norm_coe _,
    show ‖boundaryPoint z‖ = 1 from Circle.norm_coe _,mul_one] at he'
  subst r
  have hu' := boundaryPoint_injective (mul_left_cancel₀ (by exact_mod_cast h0.ne') he)
  refine ⟨hu' ▸ hu,?_⟩
  let v := t/M
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hv : v ≤ 1 := (div_le_one (by positivity)).mpr (ht'.trans hm')
  have hv0 : 0 < v := by unfold v; positivity
  have hl : 1-x ≤ (Real.exp v)⁻¹ := by
    rw [← Real.exp_neg,show -v = -t/M by unfold v; rw [neg_div]]
    exact hr.1
  have hu1 : 1-x ≤ 1/(v+1) := by
    rw [one_div]
    exact hl.trans (inv_anti₀ (by positivity) (Real.add_one_le_exp v))
  have hu2 : (1-x)*(v+1) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact hu1
  have hu3 : v ≤ 2*x := by
    by_contra! hn
    nlinarith [mul_lt_mul_of_pos_right hn (by positivity : 0 < v+1),mul_nonneg (sub_nonneg.mpr hv) hv0.le]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by nlinarith [(div_le_iff₀ (by positivity : (0:ℝ)<M)).mp hu3])

theorem tree_rectangle (P : PhaseProfile) {B : ℕ} (hb : 2*P.D+2 ≤ B) (K : ℕ)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hbt : 1 < t/2*B)
    (a b x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    treeMeasure B K t P.c (bidiscBox 0 a x b y) ≤ ENNReal.ofReal (2*x*y) := by
  classical
  let A := bidiscBox 0 a x b y
  have ha : MeasurableSet A := bidiscBox_measurable _ _ _ _ _
  let E := fun i => treeTorus B K t i ⁻¹' A
  let S := (range (2^K)).filter (fun i => (E i).Nonempty)
  have hb' : 0 < B := by omega
  have hv (i) (z : Torus2) (hz : z ∈ E i) :
      z ∈ expandedArc a x 1 ×ˢ expandedArc b y 1 ∧
      t/2 ≤ x * freq B K 0 i ∧ t/2 ≤ y * revFreq B K 0 i := by
    have h0 := leaf_window (M := freq B K 0 i) (pow_pos hb' _) ht ht' hx' (z := z.1) (a := a) hz.1
    have h1 := leaf_window (M := revFreq B K 0 i) (pow_pos hb' _) ht ht' hy' (z := z.2) (a := b) hz.2
    exact ⟨⟨h0.1,h1.1⟩,h0.2,h1.2⟩
  obtain ⟨h,hh,hc,hw⟩ := leaf_depth hb' hbt hx hy S (filter_subset _ _) (by
    intro i hi
    obtain ⟨z,hz⟩ := (mem_filter.mp hi).2
    exact (hv i z hz).2)
  let R := expandedArc a x 1 ×ˢ expandedArc b y 1
  let d := fun i z => ENNReal.ofReal ‖weight B K i P.c z‖
  let L := 2^h*(2*x*y)
  have hl : 0 ≤ L := by unfold L; positivity
  have he (i : ℕ) : ((haar2.withDensity (d i)).map (treeTorus B K t i)) A =
      ∫⁻ z in E i, d i z ∂haar2 := by
    rw [Measure.map_apply (treeTorus_continuous _ _ _ _).measurable ha,
      withDensity_apply _ (ha.preimage (treeTorus_continuous _ _ _ _).measurable)]
  rw [treeMeasure,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
  refine le_trans (b := ENNReal.ofReal ((2:ℝ)⁻¹^K) * ∑ _i ∈ S, ENNReal.ofReal L) ?_ ?_
  · apply mul_le_mul' le_rfl
    change ∑ i ∈ range (2^K), ((haar2.withDensity (d i)).map (treeTorus B K t i)) A ≤ _
    simp_rw [he]
    unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro i hi
    split
    next hne =>
      have hu : E i ⊆ R := fun z hz => (hv i z hz).1
      have hw' : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
      refine (lintegral_mono_set hu).trans ?_
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal
        (P.weight_box hb K i h hh a b x y hx hx' hy hy' (hw i (mem_filter.mpr ⟨hi,hne⟩))))
      rw [ofReal_integral_eq_lintegral_ofReal
        (hw'.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    next hn =>
      rw [Set.not_nonempty_iff_eq_empty.mp hn]
      simp
  · rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hl),← ENNReal.ofReal_mul (by positivity),
      sum_const,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    have hc' : (S.card:ℝ) ≤ 2^(K-h) := by exact_mod_cast hc
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' hl)
      (by positivity : (0:ℝ) ≤ 2⁻¹^K)).trans_eq ?_
    unfold L
    rw [← mul_assoc (2^(K-h) : ℝ),← pow_add,Nat.sub_add_cancel hh,inv_pow]
    field_simp

end
end PolydiscLean
