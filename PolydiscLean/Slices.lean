import PolydiscLean.Derivative
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
open MeasureTheory AddCircle
open scoped ENNReal
namespace PolydiscLean
noncomputable section
abbrev Torus (m : ℕ) := Fin m → Circle1
def torusMeasure (m : ℕ) : Measure (Torus m) := Measure.pi fun _ => haar1
def polydisc (m : ℕ) : Set (Fin m → ℂ) := {z | ∀ j, ‖z j‖ < 1}
variable {m : ℕ}
def ray (u : Torus m) (z : ℂ) : Fin m → ℂ := fun j => z * boundaryPoint (u j)
def slice (G : (Fin m → ℂ) → ℂ) (u : Torus m) := G ∘ ray u

theorem ray_maps (u : Torus m) : Set.MapsTo (ray u) unitDisc (polydisc m) := by
  intro z hz j
  change ‖z * boundaryPoint (u j)‖ < 1
  rw [norm_mul,show ‖boundaryPoint (u j)‖ = 1 from Circle.norm_coe _,mul_one]
  exact hz

theorem slice_diff {G : (Fin m → ℂ) → ℂ} (hG : DifferentiableOn ℂ G (polydisc m))
    (u : Torus m) : DifferentiableOn ℂ (slice G u) unitDisc := by
  have h : Differentiable ℂ (ray u) := differentiable_pi.mpr
    (fun j => differentiable_id.mul_const (boundaryPoint (u j)))
  exact hG.comp h.differentiableOn (ray_maps u)

theorem slice_zero {G : (Fin m → ℂ) → ℂ} (h : G 0 = 0) (u : Torus m) :
    slice G u 0 = 0 := by
  have e : ray u 0 = 0 := by ext j; simp [ray]
  rw [slice,Function.comp_apply,e,h]

theorem integrated_slices (p c : ℝ) (hp : 0 < p) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (G : (Fin m → ℂ) → ℂ),
    DifferentiableOn ℂ G (polydisc m) → G 0 = 0 →
    (∫⁻ u, hardyPower p (slice G u) ∂torusMeasure m) ≤ ENNReal.ofReal C *
      ∫⁻ u, areaPower p (cone c) (deriv (slice G u)) ∂torusMeasure m := by
  obtain ⟨C,hC,h⟩ := hardy_le_area p c hp hc
  refine ⟨C,hC,?_⟩
  intro n G hG h0
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun u => h _ (slice_diff hG u) (slice_zero h0 u))
end
end PolydiscLean
