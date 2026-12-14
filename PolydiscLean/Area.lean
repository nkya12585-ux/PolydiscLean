import PolydiscLean.External
import Mathlib.Tactic.Linarith
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def cone (c : ℝ) (t : Circle1) : Set ℂ :=
  {z | z ∈ unitDisc ∧ ‖z - boundaryPoint t‖ < c * (1 - ‖z‖)}

theorem cone_comparison {c : ℝ} (hc : 1 < c) (t : Circle1) :
    pauRegion c t ⊆ cone c t ∧ cone c t ⊆ pauRegion (2*c) t := by
  constructor
  · rintro z ⟨hz,h⟩
    refine ⟨hz,h.trans_le ?_⟩
    nlinarith [mul_nonneg (show 0 ≤ c by linarith) (sq_nonneg (1-‖z‖))]
  · rintro z ⟨hz,h⟩
    refine ⟨hz,h.trans_le ?_⟩
    change ‖z‖ < 1 at hz
    have a := mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz.le)
    nlinarith [mul_nonneg (show 0 ≤ c by linarith) a]

theorem area_mono {p : ℝ} (hp : 0 < p) {R S : Circle1 → Set ℂ}
    (h : ∀ t, R t ⊆ S t) (F : ℂ → ℂ) :
    areaPower p R F ≤ areaPower p S F := by
  apply lintegral_mono
  intro t
  exact ENNReal.rpow_le_rpow (lintegral_mono' (Measure.restrict_mono (h t) le_rfl)
    le_rfl) (by positivity)

theorem radial_cone (p c : ℝ) (hp : 0 < p) (hc : 1 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g unitDisc → g 0 = 0 →
    hardyPower p g ≤ ENNReal.ofReal C * areaPower p (cone c) (radial g) ∧
    areaPower p (cone c) (radial g) ≤ ENNReal.ofReal C * hardyPower p g := by
  obtain ⟨A,ha,a⟩ := pauB p c hp hc
  obtain ⟨B,_,b⟩ := pauB p (2*c) hp (by linarith)
  refine ⟨max A B,ha.trans_le (le_max_left _ _),?_⟩
  intro g hg h0
  constructor
  · exact (a g hg h0).1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      (area_mono hp (fun t => (cone_comparison hc t).1) _))
  · exact (area_mono hp (fun t => (cone_comparison hc t).2) _).trans
      ((b g hg h0).2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl))
end
end PolydiscLean
