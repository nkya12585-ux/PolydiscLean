import PolydiscLean.MeshCount
import PolydiscLean.DiscArea
open MeasureTheory Finset Metric
open scoped ENNReal
namespace PolydiscLean

theorem mesh_input_power {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (scale : ι → ℕ) (center : ι → ℂ) (arc : ι → Set Circle1) [∀ (η : Circle1) (i : ι), Decidable (η ∈ arc i)]
    (hband : ∀ i ∈ S, let t := (2:ℝ)⁻¹^(scale i)
      t/2 < 1-‖center i‖ ∧ 1-‖center i‖ ≤ t)
    (hinj : ∀ n, Set.InjOn (fun i => meshLabel ((2:ℝ)⁻¹^n) (center i))
      (↑(S.filter (fun i => scale i = n)) : Set ι))
    {c p : ℝ} (hp : 0 < p)
    (hcone : ∀ η i, i ∈ S → η ∈ arc i →
      ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8) ⊆ cone c η)
    (g : ℂ → ℂ) :
    (∫⁻ η, (∑ i ∈ S.filter (fun i => η ∈ arc i),
      ∫⁻ z in ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8), ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ^
        (p/2) ∂haar1) ≤ (867:ℝ≥0∞)^(p/2) * areaPower p (cone c) (deriv g) := by
  classical
  unfold areaPower
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro η
  have J := mesh_local_energy (S.filter (fun i => η ∈ arc i)) scale center (cone c η)
    areaMeasure (fun i hi => hband i (mem_filter.mp hi).1) (fun n i hi j hj e =>
      hinj n (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
        (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩) e)
    (cone_measurable c η) (fun i hi => hcone η i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    ((measurable_deriv g).eNorm.pow_const 2)
  have h := ENNReal.rpow_le_rpow J (show 0 ≤ p/2 by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at h
theorem mesh_input_hardy {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c)
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (scale : ι → ℕ) (center : ι → ℂ) (arc : ι → Set Circle1)
    [∀ (η : Circle1) (i : ι), Decidable (η ∈ arc i)]
    (hband : ∀ i ∈ S, let t := (2:ℝ)⁻¹^(scale i)
      t/2 < 1-‖center i‖ ∧ 1-‖center i‖ ≤ t)
    (hinj : ∀ n, Set.InjOn (fun i => meshLabel ((2:ℝ)⁻¹^n) (center i))
      (↑(S.filter (fun i => scale i = n)) : Set ι))
    (hcone : ∀ η i, i ∈ S → η ∈ arc i →
      ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8) ⊆ cone c η) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g unitDisc →
      (∫⁻ η, (∑ i ∈ S.filter (fun i => η ∈ arc i),
        ∫⁻ z in ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8), ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ^
          (p/2) ∂haar1) ≤ C * hardyPower p g := by
  obtain ⟨C,hC,H⟩ := disc_area hp hc
  refine ⟨(867:ℝ≥0∞)^(p/2)*C, ENNReal.mul_ne_top (by finiteness) hC, ?_⟩
  intro g hg
  have h := le_add_self.trans (H g hg).2
  rw [mul_assoc]
  exact (mesh_input_power S scale center arc hband hinj hp hcone g).trans
    (mul_le_mul' le_rfl h)

theorem mesh_input_hardy_uniform {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {ι : Type*} [DecidableEq ι] (S : Finset ι)
      (scale : ι → ℕ) (center : ι → ℂ) (arc : ι → Set Circle1)
      [∀ (η : Circle1) (i : ι), Decidable (η ∈ arc i)]
      (_hband : ∀ i ∈ S, let t := (2 : ℝ)⁻¹ ^ (scale i)
        t / 2 < 1 - ‖center i‖ ∧ 1 - ‖center i‖ ≤ t)
      (_hinj : ∀ n, Set.InjOn (fun i => meshLabel ((2 : ℝ)⁻¹ ^ n) (center i))
        (↑(S.filter (fun i => scale i = n)) : Set ι))
      (_hcone : ∀ η i, i ∈ S → η ∈ arc i →
        ball (center i) (((2 : ℝ)⁻¹ ^ scale i) / 8) ⊆ cone c η)
      (g : ℂ → ℂ), DifferentiableOn ℂ g unitDisc →
      (∫⁻ η, (∑ i ∈ S.filter (fun i => η ∈ arc i),
        ∫⁻ z in ball (center i) (((2 : ℝ)⁻¹ ^ scale i) / 8), ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ^
          (p / 2) ∂haar1) ≤ C * hardyPower p g := by
  obtain ⟨C, hC, H⟩ := disc_area hp hc
  refine ⟨(867 : ℝ≥0∞) ^ (p / 2) * C, ENNReal.mul_ne_top (by finiteness) hC, ?_⟩
  intro ι _ S scale center arc _ hband hinj hcone g hg
  have h := le_add_self.trans (H g hg).2
  rw [mul_assoc]
  exact (mesh_input_power S scale center arc hband hinj hp hcone g).trans
    (mul_le_mul' le_rfl h)
end PolydiscLean


