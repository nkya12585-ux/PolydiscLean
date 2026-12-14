import PolydiscLean.WindowIsolation
import PolydiscLean.VectorArea

open MeasureTheory Finset
open scoped ENNReal

namespace PolydiscLean
noncomputable section

def familyEnergy {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (f : ι → X → ℂ) : ℝ≥0∞ :=
  ∑ i, squareEnergy μ (f i)

theorem square_domination {x y z : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (h : ‖x‖ ≤ K * (‖y‖ + ‖z‖)) :
    ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * K^2) * (‖y‖ₑ ^ 2 + ‖z‖ₑ ^ 2) := by
  have hp := pow_le_pow_left₀ (norm_nonneg x) h 2
  have hab : (‖y‖ + ‖z‖)^2 ≤ 2*(‖y‖^2 + ‖z‖^2) := by
    nlinarith [sq_nonneg (‖y‖-‖z‖)]
  have he : ‖x‖^2 ≤ (2*K^2)*(‖y‖^2 + ‖z‖^2) := calc
    _ ≤ (K*(‖y‖+‖z‖))^2 := hp
    _ = K^2*(‖y‖+‖z‖)^2 := mul_pow _ _ _
    _ ≤ K^2*(2*(‖y‖^2 + ‖z‖^2)) := mul_le_mul_of_nonneg_left hab (sq_nonneg _)
    _ = _ := by ring
  have q := ENNReal.ofReal_le_ofReal he
  rwa [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ofReal_norm,ofReal_norm] at q

theorem family_energy_domination {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (f g h : ι → X → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ i, AEMeasurable (fun z => ‖h i z‖ₑ ^ 2) μ)
    (hf : ∀ i, ∀ᵐ z ∂μ, ‖f i z‖ ≤ K*(‖g i z‖+‖h i z‖)) :
    familyEnergy μ f ≤ ENNReal.ofReal (2*K^2) *
      (familyEnergy μ g + familyEnergy μ h) := by
  unfold familyEnergy
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  unfold squareEnergy
  rw [← lintegral_add_right' _ (hh i),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((hf i).mono (fun _ hz => square_domination hK hz))

def familyAreaPower {Y X ι : Type*} [MeasurableSpace Y] [MeasurableSpace X] [Fintype ι]
    (ν : Measure Y) (μ : Y → Measure X) (p : ℝ) (f : Y → ι → X → ℂ) : ℝ≥0∞ :=
  ∫⁻ y, familyEnergy (μ y) (f y) ^ (p/2) ∂ν

theorem family_area_domination {Y X ι : Type*} [MeasurableSpace Y] [MeasurableSpace X] [Fintype ι]
    (ν : Measure Y) (μ : Y → Measure X) {p K : ℝ} (hp : 0 < p) (hK : 0 ≤ K)
    (f g h : Y → ι → X → ℂ)
    (hh : ∀ y i, AEMeasurable (fun z => ‖h y i z‖ₑ ^ 2) (μ y))
    (hν : AEMeasurable (fun y => familyEnergy (μ y) (h y) ^ (p/2)) ν)
    (hf : ∀ᵐ y ∂ν, ∀ i, ∀ᵐ z ∂μ y, ‖f y i z‖ ≤ K*(‖g y i z‖+‖h y i z‖)) :
    familyAreaPower ν μ p f ≤
      (ENNReal.ofReal (2*K^2))^(p/2) * (2:ℝ≥0∞)^(p/2) *
        (familyAreaPower ν μ p g + familyAreaPower ν μ p h) := by
  have e : 0 ≤ p/2 := by positivity
  have fin : (ENNReal.ofReal (2*K^2))^(p/2) * (2:ℝ≥0∞)^(p/2) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg e ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg e (by finiteness))
  unfold familyAreaPower
  rw [← lintegral_add_right' _ hν,← lintegral_const_mul' _ _ fin]
  apply lintegral_mono_ae
  filter_upwards [hf] with y hy
  have b := ENNReal.rpow_le_rpow (family_energy_domination (μ y) (f y) (g y) (h y)
    hK (hh y) hy) e
  rw [ENNReal.mul_rpow_of_nonneg _ _ e] at b
  rw [mul_assoc]
  exact b.trans (mul_le_mul' le_rfl (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ e))

theorem window_masked_deriv {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C)
    (E : Set ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (u H : ℂ → ℂ) (z : ℂ)
    (hw : z ∈ E → ‖u z‖ ≤ 1 ∧ ‖u z-ξ‖ ≤ C*t ∧
      DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ H z) :
    ‖E.indicator (fun w => (deriv u w * H w)/(t:ℂ)) z‖ ≤
      (1+C)^2 * (‖deriv (fun w => windowBlaschke t ξ (u w) * H w) z‖ + ‖deriv H z‖) := by
  classical
  by_cases hz : z ∈ E
  · obtain ⟨ha,hb,hud,hHd⟩ := hw hz
    rw [Set.indicator_of_mem hz,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    apply (div_le_iff₀ ht).mpr
    convert window_isolate_pointwise ht ht1 hC hξ ha hb hud hHd using 1
    ring
  · rw [Set.indicator_of_notMem hz,norm_zero]
    positivity

theorem window_masked_peak_deriv {t C : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 < C)
    (E : Set ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) (u H h : ℂ → ℂ) (L : ℕ) (z : ℂ)
    (hw : z ∈ E → ‖u z‖ ≤ 1 ∧ ‖u z-ξ‖ ≤ C*t ∧
      DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ H z ∧
      H z = windowPeak t ξ (u z) L * h z) :
    ‖E.indicator (fun w => (deriv u w * h w)/(t:ℂ)) z‖ ≤
      ((1+C)^L * (1+C)^2) *
        (‖deriv (fun w => windowBlaschke t ξ (u w) * H w) z‖ + ‖deriv H z‖) := by
  classical
  by_cases hz : z ∈ E
  · obtain ⟨ha,hb,hud,hHd,he⟩ := hw hz
    have q := window_masked_deriv ht ht1 hC E hξ u H z
      (fun _ => ⟨ha,hb,hud,hHd⟩)
    rw [Set.indicator_of_mem hz] at q ⊢
    have hscale : 1 ≤ (1+C)^L * ‖windowPeak t ξ (u z) L‖ := by
      have b := peak_lower ht ht1 hC hξ ha hb L
      rw [div_pow,one_pow] at b
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp b
    have hf : ‖deriv u z * h z / (t:ℂ)‖ ≤
        (1+C)^L * ‖deriv u z * H z / (t:ℂ)‖ := by
      rw [he,show deriv u z * (windowPeak t ξ (u z) L * h z) / (t:ℂ) =
        windowPeak t ξ (u z) L * (deriv u z * h z / (t:ℂ)) by ring,norm_mul,← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hscale
    rw [mul_assoc]
    exact hf.trans (mul_le_mul_of_nonneg_left q (by positivity))
  · rw [Set.indicator_of_notMem hz,norm_zero]
    positivity
set_option maxHeartbeats 500000 in
open Classical in
theorem window_family_area {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (t : ι → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1)
    (ξ : ι → ℂ) (hξ : ∀ i, ‖ξ i‖ = 1)
    (u : Torus m → ℂ → ℂ) (E : Torus m → ι → Set ℂ)
    (G B : ι → (Fin m → ℂ) → ℂ)
    (h : Torus m → ι → ℂ → ℂ) (L : ℕ)
    (hpeak : ∀ a i z, z ∈ E a i → slice (G i) a z = windowPeak (t i) (ξ i) (u a z) L * h a i z)
    (hd : ∀ i, DifferentiableOn ℂ (G i) (polydisc m))
    (hB : ∀ a i (z : ℂ), z ∈ unitDisc →
      deriv (slice (B i) a) z =
        deriv (fun w => windowBlaschke (t i) (ξ i) (u a w) * slice (G i) a w) z)
    (hw : ∀ a i z, z ∈ E a i → z ∈ unitDisc →
      ‖u a z‖ ≤ 1 ∧ ‖u a z - ξ i‖ ≤ C * t i ∧ DifferentiableAt ℂ (u a) z) :
    familyAreaPower (coneProduct m)
      (fun a => areaMeasure.restrict (cone c a.2)) p
      (fun a i => (E a.1 i).indicator
        (fun z => deriv (u a.1) z * h a.1 i z / (t i : ℂ))) ≤
      (ENNReal.ofReal (2*((1+C)^L*(1+C)^2)^2))^(p/2) * (2:ℝ≥0∞)^(p/2) *
      (vectorArea p c B + vectorArea p c G) := by
  change _ ≤ _ * _ * (familyAreaPower (coneProduct m) (fun a => areaMeasure.restrict (cone c a.2)) p (fun a i => deriv (slice (B i) a.1)) + familyAreaPower (coneProduct m) (fun a => areaMeasure.restrict (cone c a.2)) p (fun a i => deriv (slice (G i) a.1)))
  apply family_area_domination (coneProduct m) (fun a => areaMeasure.restrict (cone c a.2)) hp (show 0 ≤ (1+C)^L*(1+C)^2 by positivity) _
    (fun a i => deriv (slice (B i) a.1)) (fun a i => deriv (slice (G i) a.1))
  · intro a i
    exact ((measurable_deriv _).eNorm.pow_const _).aemeasurable
  · exact ((Finset.measurable_sum _ (fun i _ =>
        cone_energy_measurable (hd i) c)).pow_const _).aemeasurable
  · apply ae_of_all
    intro a i
    filter_upwards [ae_restrict_mem (μ := areaMeasure) (cone_measurable c a.2)] with z hz
    rw [hB a.1 i z hz.1]
    exact window_masked_peak_deriv (ht i).1 (ht i).2 hC (E a.1 i) (hξ i) _ _ _ L _
      (fun hE => by
        obtain ⟨h₁,h₂,h₃⟩ := hw a.1 i z hE hz.1
        exact ⟨h₁,h₂,h₃,(slice_diff (hd i) a.1 z hz.1).differentiableAt
          ((show IsOpen unitDisc from isOpen_lt continuous_norm continuous_const).mem_nhds hz.1), hpeak a.1 i z hE⟩)

theorem two_vector_areas_le_hardy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (m : ℕ) (G B : ι → (Fin m → ℂ) → ℂ),
    (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
    (∀ i, DifferentiableOn ℂ (B i) (polydisc m)) →
    (∀ i, polyHardy p (G i) ≠ ∞) → (∀ i, polyHardy p (B i) ≠ ∞) →
    vectorArea p c B + vectorArea p c G ≤ A * (vectorHardy p B + vectorHardy p G) := by
  obtain ⟨A,hA,H⟩ := eq_area_vector (ι := ι) hp hc _ (Nat.le_ceil (p/2))
  refine ⟨A,hA,?_⟩
  intro m G B hG hB fG fB
  rw [mul_add]
  exact add_le_add (le_add_self.trans (H m B hB fB).2) (le_add_self.trans (H m G hG fG).2)

theorem vector_hardy_mono {m : ℕ} {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {B G : ι → (Fin m → ℂ) → ℂ}
    (h : ∀ i z, z ∈ polydisc m → ‖B i z‖ ≤ ‖G i z‖) :
    vectorHardy p B ≤ vectorHardy p G := by
  apply iSup_mono
  intro r
  apply lintegral_mono
  intro a
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply ENNReal.ofReal_le_ofReal
  apply sum_le_sum
  intro i _
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply h i
  apply ray_maps
  change ‖(r.val:ℂ)‖ < 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
  exact r.property.2

set_option maxHeartbeats 600000 in
open Classical in
theorem window_separation_hardy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c C : ℝ} (hp : 0 < p) (hc : 7 ≤ c) (hC : 0 < C) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (m : ℕ)
    (t : ι → ℝ) (_ : ∀ i, 0 < t i ∧ t i ≤ 1)
    (ξ : ι → ℂ) (_ : ∀ i, ‖ξ i‖ = 1)
    (u : Torus m → ℂ → ℂ) (E : Torus m → ι → Set ℂ)
    (G B : ι → (Fin m → ℂ) → ℂ) (h : Torus m → ι → ℂ → ℂ),
    (∀ a i z, z ∈ E a i → slice (G i) a z = windowPeak (t i) (ξ i) (u a z) L * h a i z) →
    (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
    (∀ i, DifferentiableOn ℂ (B i) (polydisc m)) →
    (∀ i, polyHardy p (G i) ≠ ∞) → (∀ i, polyHardy p (B i) ≠ ∞) →
    (∀ i z, z ∈ polydisc m → ‖B i z‖ ≤ ‖G i z‖) →
    (∀ a i (z : ℂ), z ∈ unitDisc →
      deriv (slice (B i) a) z =
        deriv (fun w => windowBlaschke (t i) (ξ i) (u a w) * slice (G i) a w) z) →
    (∀ a i z, z ∈ E a i → z ∈ unitDisc →
      ‖u a z‖ ≤ 1 ∧ ‖u a z - ξ i‖ ≤ C * t i ∧ DifferentiableAt ℂ (u a) z) →
    familyAreaPower (coneProduct m) (fun a => areaMeasure.restrict (cone c a.2)) p
      (fun a i => (E a.1 i).indicator (fun z => deriv (u a.1) z * h a.1 i z / (t i : ℂ)))
        ≤ K * vectorHardy p G := by
  obtain ⟨A,hA,HA⟩ := two_vector_areas_le_hardy (ι := ι) hp hc
  let D := (ENNReal.ofReal (2*((1+C)^L*(1+C)^2)^2))^(p/2) * (2:ℝ≥0∞)^(p/2)
  have hD : D ≠ ∞ := by
    unfold D
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness))
  refine ⟨D*A*2,by finiteness,?_⟩
  intro m t ht ξ hξ u E G B h hpeak hd hb fg fb hBG hderiv hw
  have harea := window_family_area (c := c) hp hC t ht ξ hξ u E G B h L hpeak hd hderiv hw
  have hbnd := HA m G B hd hb fg fb
  have hsum : vectorHardy p B + vectorHardy p G ≤ 2 * vectorHardy p G := by
    rw [two_mul]
    exact add_le_add (vector_hardy_mono hp hBG) le_rfl
  calc
    _ ≤ D * (vectorArea p c B + vectorArea p c G) := harea
    _ ≤ D * (A * (vectorHardy p B + vectorHardy p G)) := mul_le_mul' le_rfl hbnd
    _ ≤ D * (A * (2 * vectorHardy p G)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum)
    _ = _ := by ac_rfl

theorem two_vector_areas_le_hardy_uniform
    {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (G B : ι → (Fin m → ℂ) → ℂ),
    (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
    (∀ i, DifferentiableOn ℂ (B i) (polydisc m)) →
    (∀ i, polyHardy p (G i) ≠ ∞) → (∀ i, polyHardy p (B i) ≠ ∞) →
    vectorArea p c B + vectorArea p c G ≤ A * (vectorHardy p B + vectorHardy p G) := by
  obtain ⟨A, hA, H⟩ := eq_area_vector_uniform hp hc _ (Nat.le_ceil (p / 2))
  refine ⟨A, hA, ?_⟩
  intro ι _ _ m G B hG hB fG fB
  rw [mul_add]
  exact add_le_add (le_add_self.trans (H m B hB fB).2) (le_add_self.trans (H m G hG fG).2)

set_option maxHeartbeats 600000 in
open Classical in
theorem window_separation_hardy_uniform
    {p c C : ℝ} (hp : 0 < p) (hc : 7 ≤ c) (hC : 0 < C) (L : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (t : ι → ℝ) (_ : ∀ i, 0 < t i ∧ t i ≤ 1)
    (ξ : ι → ℂ) (_ : ∀ i, ‖ξ i‖ = 1)
    (u : Torus m → ℂ → ℂ) (E : Torus m → ι → Set ℂ)
    (G B : ι → (Fin m → ℂ) → ℂ) (h : Torus m → ι → ℂ → ℂ),
    (∀ a i z, z ∈ E a i → slice (G i) a z = windowPeak (t i) (ξ i) (u a z) L * h a i z) →
    (∀ i, DifferentiableOn ℂ (G i) (polydisc m)) →
    (∀ i, DifferentiableOn ℂ (B i) (polydisc m)) →
    (∀ i, polyHardy p (G i) ≠ ∞) → (∀ i, polyHardy p (B i) ≠ ∞) →
    (∀ i z, z ∈ polydisc m → ‖B i z‖ ≤ ‖G i z‖) →
    (∀ a i (z : ℂ), z ∈ unitDisc →
      deriv (slice (B i) a) z =
        deriv (fun w => windowBlaschke (t i) (ξ i) (u a w) * slice (G i) a w) z) →
    (∀ a i z, z ∈ E a i → z ∈ unitDisc →
      ‖u a z‖ ≤ 1 ∧ ‖u a z - ξ i‖ ≤ C * t i ∧ DifferentiableAt ℂ (u a) z) →
    familyAreaPower (coneProduct m) (fun a => areaMeasure.restrict (cone c a.2)) p
      (fun a i => (E a.1 i).indicator (fun z => deriv (u a.1) z * h a.1 i z / (t i : ℂ)))
        ≤ K * vectorHardy p G := by
  obtain ⟨A, hA, HA⟩ := two_vector_areas_le_hardy_uniform hp hc
  let D := (ENNReal.ofReal (2 * ((1 + C) ^ L * (1 + C) ^ 2) ^ 2)) ^ (p / 2) * (2 : ℝ≥0∞) ^ (p / 2)
  have hD : D ≠ ∞ := by
    unfold D
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by finiteness))
  refine ⟨D * A * 2, by finiteness, ?_⟩
  intro ι _ _ m t ht ξ hξ u E G B h hpeak hd hb fg fb hBG hderiv hw
  have harea := window_family_area (c := c) hp hC t ht ξ hξ u E G B h L hpeak hd hderiv hw
  have hbnd := HA m G B hd hb fg fb
  have hsum : vectorHardy p B + vectorHardy p G ≤ 2 * vectorHardy p G := by
    rw [two_mul]
    exact add_le_add (vector_hardy_mono hp hBG) le_rfl
  calc
    _ ≤ D * (vectorArea p c B + vectorArea p c G) := harea
    _ ≤ D * (A * (vectorHardy p B + vectorHardy p G)) := mul_le_mul' le_rfl hbnd
    _ ≤ D * (A * (2 * vectorHardy p G)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum)
    _ = _ := by ac_rfl
end
end PolydiscLean


