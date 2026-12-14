import PolydiscLean.WindowVectorMeasurable
import PolydiscLean.ArcDilation
import PolydiscLean.WindowTail

open MeasureTheory Filter Set
open scoped ENNReal

namespace PolydiscLean
noncomputable section

def arcRepresentative (x : Circle1) : ℝ :=
  (AddCircle.measurableEquivIoc (1:ℝ) 0 x).val

theorem arcRepresentative_measurable : Measurable arcRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1:ℝ) 0).measurable

theorem arcRepresentative_coe (x : Circle1) : ((arcRepresentative x : ℝ) : Circle1) = x :=
  (AddCircle.measurableEquivIoc (1:ℝ) 0).symm_apply_apply x

theorem boundary_expanded_power {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {N : ℕ} (a t : Fin N → ℝ) (ht : ∀ i, 0 < t i) (k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (v : Fin N → X → ℂ) (hv : ∀ i, Measurable (v i)) :
    (∫⁻ z : X × Circle1,
      ‖expandedVector k a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ ^ p ∂ν.prod haar1) =
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) (2^k)) v := by
  let F : X × Circle1 → ℝ≥0∞ := fun z =>
    ‖expandedVector k a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ ^ p
  have hm : Measurable F := (measurable_expandedVector_enorm a t k
    (arcRepresentative_measurable.comp measurable_snd) measurable_const
    (fun i => (hv i).comp measurable_fst)).pow_const p
  change (∫⁻ z, F z ∂ν.prod haar1) = _
  rw [lintegral_prod F hm.aemeasurable]
  unfold arcFamilyPower
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  unfold F
  rw [expandedVector_power _ _ _ _ _ _ hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hmemb : (arcRepresentative x, (1:ℝ)) ∈ polarWindow (a i) (t i) (2^k) ↔
      x ∈ expandedArc (a i) (t i) (2^k) := by
    unfold polarWindow
    change ((arcRepresentative x : ℝ) : Circle1) ∈ expandedArc (a i) (t i) (2^k) ∧
      1-(1:ℝ) ≤ min ((2:ℝ)^k*t i) 1 ↔ _
    rw [arcRepresentative_coe]
    have pos := ht i
    have b : 1-(1:ℝ) ≤ min ((2:ℝ)^k*t i) 1 := by
      rw [sub_self]
      positivity
    exact and_iff_left b
  by_cases h : x ∈ expandedArc (a i) (t i) (2^k)
  · rw [indicator_of_mem (hmemb.mpr h),indicator_of_mem h]
  · rw [indicator_of_notMem (fun e => h (hmemb.mp e)),indicator_of_notMem h]

theorem boundary_peak_pin {X : Type*} [MeasurableSpace X] (ν : Measure X)
    {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1)
    (L : ℕ) (hL : 1 < (L:ℝ)*r) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → X → ℂ),
      (∀ i, 0 < t i ∧ t i ≤ 1) → (∀ i, Measurable (v i)) →
      (∫⁻ z : X × Circle1,
         ‖peakVector L a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ^p ∂ν.prod haar1) ^ (r/p) ≤
        K * (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p) := by
  have hp : 0 < p := hr.trans hrp
  have hr2 : r < 2 := by linarith
  obtain ⟨C,hC,H⟩ := eq_max hr hrp hr2
  let q : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1)))
  have hq : q < 1 := by
    unfold q
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).mpr
      (windowTail_geometric_ratio hL).2 |>.trans_eq ENNReal.ofReal_one
  have hqsum : (∑' k, q^k) ≠ ∞ := ((tsum_geometric_lt_top (r := q)).mpr hq).ne
  let D : ℝ≥0∞ := ENNReal.ofReal ((6:ℝ)^((L:ℝ)*r))
  let A := C^(r/p)*2
  have hA : A ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC) (by finiteness)
  refine ⟨D*A*(∑' k, q^k),by unfold D; finiteness,?_⟩
  intro N a t v ht hv
  let R := (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p)
  have hm (k : ℕ) : Measurable (fun z : X × Circle1 =>
      ‖expandedVector k a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ) :=
    measurable_expandedVector_enorm a t k (arcRepresentative_measurable.comp measurable_snd)
      measurable_const (fun i => (hv i).comp measurable_fst)
  have hb (k : ℕ) : (∫⁻ z : X × Circle1,
        ‖expandedVector k a t (arcRepresentative z.2) 1 (fun i => v i z.1)‖ₑ^p ∂ν.prod haar1) ^ (r/p)
      ≤ ENNReal.ofReal ((2:ℝ)^k) * ((A*R) * 1) := by
    rw [boundary_expanded_power ν a t (fun i => (ht i).1) k hp.le v hv]
    have b := ENNReal.rpow_le_rpow (H ν N a t v (2^k) (one_le_pow₀ (by norm_num)) ht)
      (show 0 ≤ r/p by positivity)
    have e : (p/r)*(r/p)=1 := by field_simp
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul,e,ENNReal.rpow_one,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at b
    exact b.trans_eq (by unfold A R; ring)
  have h := polar_peak_geometric_integral (ν.prod haar1) L a t ht hr hr1 hrp.le
    (fun z => arcRepresentative z.2) (fun _ => 1)
    (ae_of_all _ fun _ => ⟨zero_le_one,le_rfl⟩) (fun z i => v i z.1)
    hm (A*R) (fun _ => 1) hb
  simp only [mul_one] at h
  exact h.trans_eq (by change D*(A*R)*(∑' k, q^k) = D*A*(∑' k, q^k)*R; ac_rfl)

theorem polar_peak_pout_uniform {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {p r : ℝ} (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure X) (ν : Measure Y) (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ)
      (θ ρ : X → ℝ) (η : X → Y) (s : ℝ) (A : ℝ → ℝ≥0∞),
      (∀ i, 0 < t i ∧ t i ≤ 1) → (∀ i, Measurable (v i)) →
      Measurable θ → Measurable ρ → Measurable η →
      (∀ᵐ x ∂μ, 0 ≤ ρ x ∧ ρ x ≤ 1) →
      (∀ k, (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ≤
        A (min ((2:ℝ)^k*s) 1) * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) (2^k)) v) →
      (∫⁻ x, ‖peakVector L a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ^ (r/p) ≤
        K * (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p) *
          ∑' k, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k *
            (A (min ((2:ℝ)^k*s) 1))^(r/p) := by
  have hp : 0 < p := hr.trans hrp
  obtain ⟨C,hC,H⟩ := eq_max hr hrp (show r < 2 by linarith)
  let D : ℝ≥0∞ := ENNReal.ofReal ((6:ℝ)^((L:ℝ)*r))
  let K₀ := C^(r/p)*2
  have hK₀ : K₀ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC) (by finiteness)
  refine ⟨D*K₀, by unfold D; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀,?_⟩
  intro μ ν N a t v θ ρ η s A ht hv hθ hρ hη hrange htest
  let R := (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p)
  have hm (k : ℕ) := measurable_expandedVector_enorm a t k hθ hρ
    (v := fun x i => v i (η x)) (fun i => (hv i).comp hη)
  have hb (k : ℕ) : (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ^ (r/p) ≤
      ENNReal.ofReal ((2:ℝ)^k) * ((K₀*R) * (A (min ((2:ℝ)^k*s) 1))^(r/p)) := by
    have x := (htest k).trans (mul_le_mul' le_rfl (H ν N a t v (2^k) (one_le_pow₀ (by norm_num)) ht))
    have b := ENNReal.rpow_le_rpow x (show 0 ≤ r/p by positivity)
    have e : (p/r)*(r/p)=1 := by field_simp
    simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ r/p by positivity)] at b
    rw [← ENNReal.rpow_mul (x := ENNReal.ofReal (2 * (2:ℝ)^k)),e,ENNReal.rpow_one,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat] at b
    exact b.trans_eq (by unfold K₀ R; ring)
  have q := polar_peak_geometric_integral μ L a t ht hr hr1 hrp.le θ ρ hrange
    (fun x i => v i (η x)) hm (K₀*R) (fun k => (A (min ((2:ℝ)^k*s) 1))^(r/p)) hb
  exact q.trans_eq (by rw [mul_assoc D K₀ R])

theorem polar_peak_pout {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ)
      (θ ρ : X → ℝ) (η : X → Y) (s : ℝ) (A : ℝ → ℝ≥0∞),
      (∀ i, 0 < t i ∧ t i ≤ 1) → (∀ i, Measurable (v i)) →
      Measurable θ → Measurable ρ → Measurable η →
      (∀ᵐ x ∂μ, 0 ≤ ρ x ∧ ρ x ≤ 1) →
      (∀ k, (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ≤
        A (min ((2:ℝ)^k*s) 1) * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) (2^k)) v) →
      (∫⁻ x, ‖peakVector L a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ^ (r/p) ≤
        K * (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p) *
          ∑' k, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k *
            (A (min ((2:ℝ)^k*s) 1))^(r/p) := by
  obtain ⟨K, hK, H⟩ := polar_peak_pout_uniform (X := X) (Y := Y) hr hrp hr1 L
  exact ⟨K, hK, H μ ν⟩

end
end PolydiscLean
