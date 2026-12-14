import PolydiscLean.BoundaryPeaks

open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def PolarTestBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (θ ρ : X → ℝ) (η : X → Y)
    (P : (Y → ℂ) → Prop) (p s : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ),
    (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) → (∀ i, P (v i)) →
    (∫⁻ x, ‖expandedVector 0 a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ≤
      M * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v

def polarTestConstant {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (θ ρ : X → ℝ) (η : X → Y)
    (P : (Y → ℂ) → Prop) (p s : ℝ) : ℝ≥0∞ :=
  ⨅ M : {M : ℝ≥0∞ // PolarTestBound μ ν θ ρ η P p s M}, M.val

theorem polarTestConstant_mono {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (θ ρ : X → ℝ) (η : X → Y)
    (P : (Y → ℂ) → Prop) (p : ℝ) :
    Monotone (polarTestConstant μ ν θ ρ η P p) := by
  intro s S h
  unfold polarTestConstant
  apply le_iInf
  intro M
  have hb : PolarTestBound μ ν θ ρ η P p s M.val :=
    fun N a t v ht hv => M.property N a t v (fun i => ⟨(ht i).1, (ht i).2.1.trans h, (ht i).2.2⟩) hv
  exact iInf_le (fun c : {c : ℝ≥0∞ // PolarTestBound μ ν θ ρ η P p s c} => c.val) ⟨M.val,hb⟩

theorem polarTestConstant_controls {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (θ ρ : X → ℝ) (η : X → Y)
    (P : (Y → ℂ) → Prop) (p s : ℝ)
    (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) (hv : ∀ i, P (v i))
    (hbounded : ∃ M, PolarTestBound μ ν θ ρ η P p s M)
    (hfinite : arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v ≠ ∞) :
    (∫⁻ x, ‖expandedVector 0 a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ≤
      polarTestConstant μ ν θ ρ η P p s *
        arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v := by
  let I := {M : ℝ≥0∞ // PolarTestBound μ ν θ ρ η P p s M}
  let B := arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v
  by_cases h0 : B = 0
  · by_cases hi : Nonempty I
    · obtain ⟨M⟩ := hi
      have e := M.property N a t v ht hv
      change _ ≤ M.val * B at e
      rw [h0,mul_zero] at e
      exact e.trans (zero_le)
    · obtain ⟨M,hM⟩ := hbounded
      exact (hi ⟨⟨M,hM⟩⟩).elim
  · change _ ≤ (⨅ M : I, M.val) * B
    rw [ENNReal.iInf_mul_of_ne h0 hfinite]
    exact le_iInf (fun M : I => M.property N a t v ht hv)

theorem arcFamilyPower_ne_top {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν]
    {N : ℕ} {p : ℝ} (hp : 0 ≤ p) (S : Fin N → Set Circle1) (v : Fin N → Y → ℂ)
    (hb : ∀ i, ∃ M : ℝ, ∀ y, ‖v i y‖ ≤ M) : arcFamilyPower ν p S v ≠ ∞ := by
  classical
  choose M hM using hb
  let C : ℝ≥0∞ := ∑ i, ENNReal.ofReal (M i)^2
  have e : arcFamilyPower ν p S v ≤ C^(p/2) * ν univ := by
    unfold arcFamilyPower
    rw [← lintegral_const]
    apply lintegral_mono
    intro y
    refine (lintegral_mono (g := fun _ : Circle1 => C^(p/2)) (fun x => ?_)).trans_eq (by simp)
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    by_cases hx : x ∈ S i
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (by simp) (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM i y)) _
    · rw [indicator_of_notMem hx]
      exact zero_le
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by unfold C; exact ENNReal.sum_ne_top.mpr (fun _ _ => by finiteness))) (by finiteness)) e

theorem expandedArc_relength (a t k : ℝ) :
    expandedArc a (min (k*t) 1) 1 = expandedArc a t k := by
  simp [expandedArc]

open Classical in
theorem expandedVector_relength {I : Type*} (a t : I → ℝ) (k : ℕ) (x ρ : ℝ)
    (v : I → ℂ) :
    expandedVector 0 a (fun i => min ((2:ℝ)^k*t i) 1) x ρ v =
      expandedVector k a t x ρ v := by
  have e (i : I) : polarWindow (a i) (min ((2:ℝ)^k*t i) 1) ((2:ℝ)^0) =
      polarWindow (a i) (t i) (2^k) := by
    simp [polarWindow, expandedArc_relength]
  simp only [expandedVector,e]

theorem scaled_polar_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν]
    (θ ρ : X → ℝ) (η : X → Y) (P : (Y → ℂ) → Prop) {p s : ℝ} (hp : 0 < p)
    (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ s) (hv : ∀ i, P (v i))
    (hb : ∀ i, ∃ M : ℝ, ∀ y, ‖v i y‖ ≤ M)
    (hex : ∀ s ∈ Ioc (0:ℝ) 1, ∃ M, PolarTestBound μ ν θ ρ η P p s M)
    (k : ℕ) :
    (∫⁻ x, ‖expandedVector k a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ≤
      polarTestConstant μ ν θ ρ η P p (min ((2:ℝ)^k*s) 1) *
        arcFamilyPower ν p (fun i => expandedArc (a i) (t i) (2^k)) v := by
  by_cases hs : 0 < s
  · let T : Fin N → ℝ := fun i => min ((2:ℝ)^k*t i) 1
    have hT : ∀ i, 0 < T i ∧ T i ≤ min ((2:ℝ)^k*s) 1 ∧ T i ≤ 1 := by
      intro i
      exact ⟨lt_min (mul_pos (by positivity) (ht i).1) zero_lt_one,
        min_le_min (mul_le_mul_of_nonneg_left (ht i).2 (by positivity)) le_rfl,min_le_right _ _⟩
    have e := polarTestConstant_controls μ ν θ ρ η P p _ N a T v hT hv
      (hex _ ⟨lt_min (by positivity) zero_lt_one, min_le_right _ _⟩)
      (arcFamilyPower_ne_top ν hp.le _ v hb)
    simpa only [T, expandedVector_relength,expandedArc_relength] using e
  · have : IsEmpty (Fin N) := ⟨fun i => hs ((ht i).1.trans_le (ht i).2)⟩
    have e : (fun x => expandedVector k a t (θ x) (ρ x) (fun i => v i (η x))) = fun _ => 0 := by
      funext x
      ext i
      exact isEmptyElim i
    have hzero (x : X) : expandedVector k a t (θ x) (ρ x) (fun i => v i (η x)) = 0 :=
      congrFun e x
    simp [hzero, ENNReal.zero_rpow_of_pos hp]

theorem polar_pout_of_testing {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure ν] {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1) (L : ℕ)
    (θ ρ : X → ℝ) (η : X → Y)
    (hθ : Measurable θ) (hρ : Measurable ρ) (hη : Measurable η)
    (hunit : ∀ᵐ x ∂μ, 0 ≤ ρ x ∧ ρ x ≤ 1)
    (P : (Y → ℂ) → Prop)
    (hex : ∀ s ∈ Ioc (0:ℝ) 1, ∃ M, PolarTestBound μ ν θ ρ η P p s M) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (s : ℝ) (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ),
      (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) →
      (∀ i, P (v i)) → (∀ i, Measurable (v i)) →
      (∀ i, ∃ M : ℝ, ∀ y, ‖v i y‖ ≤ M) →
      (∫⁻ x, ‖peakVector L a t (θ x) (ρ x) (fun i => v i (η x))‖ₑ^p ∂μ) ^ (r/p) ≤
        K * (arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v)^(r/p) *
          ∑' k, (ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1))))^k *
            (polarTestConstant μ ν θ ρ η P p (min ((2:ℝ)^k*s) 1))^(r/p) := by
  obtain ⟨K,hK,H⟩ := polar_peak_pout μ ν hr hrp hr1 L
  refine ⟨K,hK,?_⟩
  intro s N a t v ht hP hv hb
  exact H N a t v θ ρ η s (polarTestConstant μ ν θ ρ η P p) (fun i => ⟨(ht i).1,(ht i).2.2⟩)
    hv hθ hρ hη hunit
    (scaled_polar_test μ ν θ ρ η P (hr.trans hrp) N a t v (fun i => ⟨(ht i).1,(ht i).2.1⟩)
      hP hb hex)

end
end PolydiscLean
