import PolydiscLean.Khintchine
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
open MeasureTheory
open scoped ENNReal
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

def khLow (p : ℝ) := ENNReal.ofReal (48 * (4:ℝ)^(p/2))
def khHigh (n : ℕ) := ENNReal.ofReal (1 + khConst n)

theorem khConst_pos (n : ℕ) : 0 < khConst n := by
  induction n with
  | zero => simp [khConst]
  | succ n ih => rw [khConst]; positivity

theorem kh_extended (x : ι → E) (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * (ENNReal.ofReal (variance x)) ^ (p/2) ≤
      khLow p * ∑ s, ‖walk x s‖ₑ ^ p ∧
    ∑ s, ‖walk x s‖ₑ ^ p ≤ khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) *
      (ENNReal.ofReal (variance x)) ^ (p/2) := by
  obtain ⟨l,r⟩ := khintchine x p hp n hn
  have h := khConst_pos n
  have e : ENNReal.ofReal (∑ s, ‖walk x s‖ ^ p) = ∑ s, ‖walk x s‖ₑ ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm]
  have a := ENNReal.ofReal_le_ofReal l
  have b := ENNReal.ofReal_le_ofReal r
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_rpow_of_nonneg (variance_nonneg x) (by positivity),
    ENNReal.ofReal_mul (by positivity), e] at a
  rw [e,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast,← ENNReal.ofReal_rpow_of_nonneg (variance_nonneg x) (by positivity)] at b
  exact ⟨a,b⟩

variable {α : Type*} [MeasurableSpace α]
def vectorPower (μ : Measure α) (p : ℝ) (X : α → ι → E) :=
  ∫⁻ t, (ENNReal.ofReal (variance (X t))) ^ (p/2) ∂μ
def signPower (μ : Measure α) (p : ℝ) (X : α → ι → E) (s : ι → Bool) :=
  ∫⁻ t, ‖walk (X t) s‖ₑ ^ p ∂μ

theorem kh_integral (μ : Measure α) (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n)
    (X : α → ι → E) (hX : ∀ s, AEMeasurable (fun t => ‖walk (X t) s‖ₑ ^ p) μ) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * vectorPower μ p X ≤ khLow p * ∑ s, signPower μ p X s ∧
    ∑ s, signPower μ p X s ≤ khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * vectorPower μ p X := by
  unfold signPower vectorPower khLow khHigh
  rw [← lintegral_finsetSum' univ (fun s _ => hX s)]
  constructor
  · rw [← lintegral_const_mul' _ _ (by finiteness),← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono (fun t => (kh_extended (X t) p hp n hn).1)
  · rw [← lintegral_const_mul' _ _ (by finiteness)]
    exact lintegral_mono (fun t => (kh_extended (X t) p hp n hn).2)
end
end PolydiscLean
