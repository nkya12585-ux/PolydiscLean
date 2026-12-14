import PolydiscLean.PolarTesting
import PolydiscLean.RadialTrace
import PolydiscLean.WindowTest
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open AddCircle MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean

noncomputable def discAngle (z : ℂ) : ℝ := Complex.arg z / (2 * Real.pi)

theorem measurable_discAngle : Measurable discAngle :=
  Complex.measurable_arg.div_const _

theorem disc_polar_reconstruction (z : ℂ) :
    (‖z‖ : ℂ) * boundaryPoint (discAngle z : Circle1) = z := by
  unfold boundaryPoint discAngle
  rw [fourier_one, toCircle_apply_mk]
  have he : 2 * Real.pi / 1 * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp
  rw [he, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem boundaryPoint_injective : Function.Injective boundaryPoint := by
  intro x y h
  apply injective_toCircle (T := 1) one_ne_zero
  apply Subtype.ext
  simpa only [boundaryPoint, fourier_one] using h

noncomputable def discWindow (a t : ℝ) : Set ℂ :=
  (fun z : Circle1 × ℝ => (z.2 : ℂ) * boundaryPoint z.1) ''
    (expandedArc a t 1 ×ˢ Icc (1 - t) 1)

theorem expandedArc_full (a : ℝ) : expandedArc a 1 1 = univ := by
  unfold expandedArc
  simp only [mul_one, min_self]
  have he : a + 1 / 2 = (a - 1 / 2) + (1:ℝ) := by ring
  rw [he, AddCircle.coe_image_Icc_eq]

theorem mem_discWindow_iff {z : ℂ} {a t : ℝ} (ht : t ≤ 1) (hz : ‖z‖ ≤ 1) :
    z ∈ discWindow a t ↔ (discAngle z, ‖z‖) ∈ polarWindow a t 1 := by
  change z ∈ discWindow a t ↔
    (discAngle z : Circle1) ∈ expandedArc a t 1 ∧ 1 - ‖z‖ ≤ min (1*t) 1
  rw [one_mul, min_eq_left ht]
  constructor
  · rintro ⟨⟨x,r⟩,⟨hx,hr⟩,e⟩
    have hr0 : 0 ≤ r := (sub_nonneg.mpr ht).trans hr.1
    have en : ‖z‖ = r := by
      rw [← e]
      simp [show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _, abs_of_nonneg hr0]
    refine ⟨?_, by rw [en]; linarith [hr.1]⟩
    rcases hr0.eq_or_lt with h0 | hpos
    · have hfull : t = 1 := by linarith [hr.1]
      rw [hfull, expandedArc_full]
      exact mem_univ _
    · have hc : (r : ℂ) * boundaryPoint (discAngle z : Circle1) = (r : ℂ) * boundaryPoint x := by
        conv_lhs => rw [← en, disc_polar_reconstruction]
        exact e.symm
      have earg := boundaryPoint_injective
        (mul_left_cancel₀ (by exact_mod_cast hpos.ne') hc)
      simpa only [earg] using hx
  · rintro ⟨ha, hr⟩
    exact ⟨((discAngle z : Circle1), ‖z‖), ⟨ha, by constructor <;> linarith⟩,
      disc_polar_reconstruction z⟩


theorem disc_window_test_power {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {N : ℕ} (a t : Fin N → ℝ) (ht : ∀ i, t i ≤ 1)
    (u : X → ℂ) (η : X → Y) (v : Fin N → Y → ℂ)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x, ‖expandedVector 0 a t (discAngle (u x)) ‖u x‖
      (fun i => v i (η x))‖ₑ ^ p ∂μ) =
    testPower p μ (fun i => u ⁻¹' discWindow (a i) (t i))
      (fun i x => v i (η x)) := by
  unfold testPower
  apply lintegral_congr_ae
  filter_upwards [hu] with x hx
  rw [expandedVector_power _ _ _ _ _ _ hp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hm : x ∈ u ⁻¹' discWindow (a i) (t i) ↔
      (discAngle (u x), ‖u x‖) ∈ polarWindow (a i) (t i) (2^0) := by
    simpa only [pow_zero, mem_preimage] using (mem_discWindow_iff (ht i) hx)
  by_cases hw : x ∈ u ⁻¹' discWindow (a i) (t i)
  · rw [indicator_of_mem (hm.mp hw), indicator_of_mem hw]
  · rw [indicator_of_notMem (fun h => hw (hm.mpr h)), indicator_of_notMem hw]


def DiscWindowTestBound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (u : X → ℂ) (η : X → Y)
    (P : (Y → ℂ) → Prop) (p s : ℝ) (M : ℝ≥0∞) : Prop :=
  ∀ (N : ℕ) (a t : Fin N → ℝ) (v : Fin N → Y → ℂ),
    (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) → (∀ i, P (v i)) →
    testPower p μ (fun i => u ⁻¹' discWindow (a i) (t i))
        (fun i x => v i (η x)) ≤
      M * arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v

theorem discWindowTestBound_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (u : X → ℂ) (η : X → Y)
    (P : (Y → ℂ) → Prop) {p s : ℝ} (hp : 0 ≤ p) (M : ℝ≥0∞)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    DiscWindowTestBound μ ν u η P p s M ↔
      PolarTestBound μ ν (fun x => discAngle (u x)) (fun x => ‖u x‖) η P p s M := by
  constructor
  · intro h N a t v ht hv
    rw [disc_window_test_power μ a t (fun i => (ht i).2.2) u η v hu hp]
    exact h N a t v ht hv
  · intro h N a t v ht hv
    rw [← disc_window_test_power μ a t (fun i => (ht i).2.2) u η v hu hp]
    exact h N a t v ht hv

theorem discWindowTestConstant_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (u : X → ℂ) (η : X → Y)
    (P : (Y → ℂ) → Prop) {p s : ℝ} (hp : 0 ≤ p) (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    (⨅ M : {M : ℝ≥0∞ // DiscWindowTestBound μ ν u η P p s M}, M.val) =
      polarTestConstant μ ν (fun x => discAngle (u x)) (fun x => ‖u x‖) η P p s := by
  unfold polarTestConstant
  have h (M : ℝ≥0∞) := discWindowTestBound_iff μ ν u η P hp M hu (s := s)
  apply le_antisymm
  · apply le_iInf
    intro M
    exact iInf_le _ (⟨M.val, (h M.val).mpr M.property⟩ :
      {M : ℝ≥0∞ // DiscWindowTestBound μ ν u η P p s M})
  · apply le_iInf
    intro M
    exact iInf_le _ (⟨M.val, (h M.val).mp M.property⟩ :
      {M : ℝ≥0∞ // PolarTestBound μ ν (fun x => discAngle (u x)) (fun x => ‖u x‖) η P p s M})


noncomputable def boundaryValues {d : ℕ} (x : Torus d) : Fin d → ℂ :=
  fun j => boundaryPoint (x j)

theorem measurable_boundaryValues (d : ℕ) :
    Measurable (boundaryValues : Torus d → Fin d → ℂ) :=
  (continuous_pi fun j => (fourier (T := (1:ℝ)) 1).continuous.comp
    (continuous_apply j)).measurable

theorem arcFamilyPower_polydisc_boundary {d N : ℕ} (p : ℝ) (j : Fin (d + 1))
    (S : Fin N → Set Circle1) (hS : ∀ i, MeasurableSet (S i))
    (v : Fin N → (Fin d → ℂ) → ℂ) (hv : ∀ i, Measurable (v i)) :
    arcFamilyPower ((torusMeasure d).map boundaryValues) p S v =
      ∫⁻ x : Torus (d + 1), (∑ i, (S i).indicator
        (fun _ => ‖v i (boundaryValues (j.removeNth x))‖ₑ ^ 2) (x j)) ^ (p / 2)
          ∂torusMeasure (d + 1) := by
  let F := fun a : Circle1 × (Fin d → ℂ) => (∑ i, (S i).indicator
      (fun _ => ‖v i a.2‖ₑ ^ 2) a.1) ^ (p/2)
  have hF : Measurable F := by
    apply Measurable.pow_const
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have e : (fun a : Circle1 × (Fin d → ℂ) => (S i).indicator
        (fun _ => ‖v i a.2‖ₑ ^ 2) a.1) =
          (Prod.fst ⁻¹' S i).indicator (fun a => ‖v i a.2‖ₑ ^ 2) := by
      funext a
      by_cases ha : a.1 ∈ S i <;> simp [Set.indicator, ha]
    rw [e]
    exact (((hv i).comp measurable_snd).eNorm.pow_const _).indicator
      (measurable_fst (hS i))
  unfold arcFamilyPower
  change (∫⁻ y, ∫⁻ t, F (t,y) ∂haar1 ∂(torusMeasure d).map boundaryValues) = _
  rw [lintegral_map (hF.lintegral_prod_left) (measurable_boundaryValues d)]
  let G := fun a : Circle1 × Torus d => F (a.1, boundaryValues a.2)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk
    ((measurable_boundaryValues d).comp measurable_snd))
  change (∫⁻ y, ∫⁻ t, G (t,y) ∂haar1 ∂torusMeasure d) = _
  rw [← lintegral_prod_symm G hG.aemeasurable]
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => Circle1) j)
      (torusMeasure (d + 1)) (haar1.prod (torusMeasure d)) :=
    measurePreserving_piFinSuccAbove (fun _ => haar1) j
  rw [← hmp.lintegral_comp hG]
  rfl


noncomputable def oneCoordinateTestPowerConstant {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) (p s : ℝ) (j : Fin (d + 1)) : ℝ≥0∞ :=
  ⨅ M : {M : ℝ≥0∞ // DiscWindowTestBound μ
    ((torusMeasure d).map boundaryValues) (fun w => w j) j.removeNth
    (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P)
    p s M}, M.val

theorem oneCoordinateTestPowerConstant_eq_polar {d : ℕ}
    (μ : Measure (Fin (d + 1) → ℂ)) {p s : ℝ} (hp : 0 ≤ p)
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) (j : Fin (d + 1)) :
    oneCoordinateTestPowerConstant μ p s j =
      polarTestConstant μ ((torusMeasure d).map boundaryValues)
        (fun w => discAngle (w j)) (fun w => ‖w j‖) j.removeNth
        (fun f => ∃ P : MvPolynomial (Fin d) ℂ, f = fun w => MvPolynomial.eval w P)
        p s :=
  discWindowTestConstant_eq μ _ (fun w => w j) j.removeNth _ hp
    (hμ.mono fun _ hw => hw j)

theorem oneCoordinate_polynomial_boundary {d N : ℕ} (p : ℝ)
    (j : Fin (d + 1)) (a t : Fin N → ℝ) (P : Fin N → MvPolynomial (Fin d) ℂ) :
    arcFamilyPower ((torusMeasure d).map boundaryValues) p
      (fun i => expandedArc (a i) (t i) 1)
      (fun i w => MvPolynomial.eval w (P i)) =
      ∫⁻ x : Torus (d + 1), (∑ i, (expandedArc (a i) (t i) 1).indicator
        (fun _ => ‖MvPolynomial.eval (boundaryValues (j.removeNth x)) (P i)‖ₑ ^ 2)
        (x j)) ^ (p/2) ∂torusMeasure (d + 1) :=
  arcFamilyPower_polydisc_boundary p j _ (fun i => measurable_expandedArc (a i) (t i) 1)
    _ (fun i => (differentiable_mvPolynomial_eval (P i)).continuous.measurable)

end PolydiscLean
