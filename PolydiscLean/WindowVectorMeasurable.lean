import PolydiscLean.PeakFamilyMajorant
import PolydiscLean.ArcMaximal

open MeasureTheory Finset
open scoped ENNReal

namespace PolydiscLean
noncomputable section

theorem euclidean_enorm_power {I : Type*} [Fintype I] (v : EuclideanSpace ℂ I) {p : ℝ}
    (hp : 0 ≤ p) :
    ‖v‖ₑ ^ p = (∑ i, ‖v i‖ₑ^2) ^ (p/2) := by
  have h : ‖v‖ₑ ^ 2 = ∑ i, ‖v i‖ₑ^2 := by
    have q := congrArg ENNReal.ofReal (EuclideanSpace.norm_sq_eq v)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at q
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using q
  rw [← h,← ENNReal.rpow_two,← ENNReal.rpow_mul,show 2*(p/2)=p by ring]

open Classical in
theorem expandedVector_power {I : Type*} [Fintype I] (a t : I → ℝ) (k : ℕ)
    (x ρ : ℝ) (v : I → ℂ) {p : ℝ} (hp : 0 ≤ p) :
    ‖expandedVector k a t x ρ v‖ₑ ^ p =
      (∑ i, (polarWindow (a i) (t i) (2^k)).indicator (fun _ => ‖v i‖ₑ^2) (x,ρ))^(p/2) := by
  rw [euclidean_enorm_power _ hp]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : (x,ρ) ∈ polarWindow (a i) (t i) (2^k) <;> simp [expandedVector,h]

theorem measurable_polarWindow (a t c : ℝ) : MeasurableSet (polarWindow a t c) := by
  exact ((measurable_expandedArc a t c).preimage
    (AddCircle.measurable_mk'.comp measurable_fst)).inter
    (measurableSet_le (measurable_const.sub measurable_snd) measurable_const)

theorem measurable_expandedVector_enorm {X I : Type*} [MeasurableSpace X] [Fintype I]
    (a t : I → ℝ) (k : ℕ) {θ ρ : X → ℝ} (hθ : Measurable θ) (hρ : Measurable ρ)
    {v : X → I → ℂ} (hv : ∀ i, Measurable (fun x => v x i)) :
    Measurable (fun x => ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ) := by
  classical
  have e (x : X) : ‖expandedVector k a t (θ x) (ρ x) (v x)‖ₑ =
      (∑ i, (polarWindow (a i) (t i) (2^k)).indicator
        (fun _ => ‖v x i‖ₑ^2) (θ x,ρ x))^((1:ℝ)/2) := by
    simpa only [ENNReal.rpow_one] using
      expandedVector_power a t k (θ x) (ρ x) (v x) (p := 1) zero_le_one
  simp_rw [e]
  apply Measurable.pow_const
  apply Finset.measurable_sum
  intro i _
  have hs : MeasurableSet ((fun x => (θ x,ρ x)) ⁻¹' polarWindow (a i) (t i) (2^k)) :=
    (measurable_polarWindow _ _ _).preimage (hθ.prodMk hρ)
  have e := ((hv i).eNorm.pow_const (2:ℕ)).indicator hs
  exact e

end
end PolydiscLean

