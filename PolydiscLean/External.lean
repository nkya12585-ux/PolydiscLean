import PolydiscLean.Counterexample.HaarCharacter
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory AddCircle
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def unitDisc : Set ℂ := {z | ‖z‖ < 1}
def boundaryPoint (t : Circle1) : ℂ := fourier 1 t
def areaMeasure : Measure ℂ := (ENNReal.ofReal Real.pi)⁻¹ • volume
def hardyPower (p : ℝ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r : Set.Ioo (0:ℝ) 1, ∫⁻ t, ‖g ((r.val : ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1

def pauRegion (α : ℝ) (t : Circle1) : Set ℂ :=
  {z | z ∈ unitDisc ∧ ‖z - boundaryPoint t‖ < α / 2 * (1 - ‖z‖^2)}
def areaPower (p : ℝ) (R : Circle1 → Set ℂ) (F : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ t, (∫⁻ z in R t, ‖F z‖ₑ ^ 2 ∂areaMeasure) ^ (p / 2) ∂haar1
def radial (g : ℂ → ℂ) (z : ℂ) := z * deriv g z

/-- J. Pau, JFA 270 (2016), Theorem B, arXiv:1312.0727 §2.4.
Dimension one, zero at the origin. Both norms raised to p, allowing infinity. -/
axiom pauB (p α : ℝ) (hp : 0 < p) (ha : 1 < α) :
  ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g unitDisc → g 0 = 0 →
    hardyPower p g ≤ ENNReal.ofReal C * areaPower p (pauRegion α) (radial g) ∧
    areaPower p (pauRegion α) (radial g) ≤ ENNReal.ofReal C * hardyPower p g
/-- Centered Hardy–Littlewood maximal function on the real line. -/
def centeredMax (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : Set.Ioi (0 : ℝ),
    (ENNReal.ofReal (2 * r.val))⁻¹ *
      ∫⁻ y in Set.Ioo (x - r.val) (x + r.val), ‖f y‖ₑ ∂volume

/-- L. Deleaval and C. Kriegler, Rev. Mat. Iberoam. 35 (2019), 101–123,
Theorem 1 (DOI 10.4171/RMI/1050, arXiv:1703.08327).
Finite families on the real line. Constants are for the a-th power of the mixed norm. -/
axiom deleavalKriegler (a b : ℝ) (ha : 1 < a) (hb : 1 < b) :
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ f : Fin N → ℝ → ℂ,
    (∀ j, Measurable (f j)) →
    (∫⁻ x, (∑ j, ‖f j x‖ₑ ^ b) ^ (a / b) ∂volume) < ∞ →
    (∫⁻ x, (∑ j, centeredMax (f j) x ^ b) ^ (a / b) ∂volume) ≤
      ENNReal.ofReal C * ∫⁻ x, (∑ j, ‖f j x‖ₑ ^ b) ^ (a / b) ∂volume
end
end PolydiscLean
