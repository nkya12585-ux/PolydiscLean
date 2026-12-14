import PolydiscLean.OpenTentMass
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packCost (d : ℕ) := ENNReal.ofReal (((50*338:ℝ)^d)^2)

theorem packOpen (w : SchIndex d → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q)
    (hw : ∑' S, w S ^ q ≠ ∞) {Ω : Set (Torus d)} (hΩ : MeasurableSet Ω)
    (h : ∀ R, w R ≠ 0 → 1 ≤ (50*338:ℝ)^d * packAvg (packIndicator Ω) R) :
    ∑' R, ENNReal.ofReal (schVolume R) * w R ≤
      packCost d * packBound d q * (∑' S, w S ^ q)^q⁻¹ * torusMeasure d Ω := by
  have hi (u : Torus d → ℝ) (hu : Continuous u) :
      Integrable (fun x => u x * packIndicator Ω x) (torusMeasure d) := by
    exact ((pack_cont_integrable hu).indicator hΩ).congr
      (ae_of_all _ fun x => by by_cases hx : x ∈ Ω <;> simp [packIndicator,hx])
  have he : (fun x => (packIndicator Ω x)^2) = packIndicator Ω := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [packIndicator,hx]
  have hg : Integrable (fun x => (packIndicator Ω x)^2) (torusMeasure d) := by
    rw [he]
    exact (integrable_const _).indicator hΩ
  have ht := packEstimate w hq hw hi hg
  have hs : ENNReal.ofReal (∫ x, (packIndicator Ω x)^2 ∂torusMeasure d) = torusMeasure d Ω := by
    rw [he,packIndicator,integral_indicator hΩ,setIntegral_const,smul_eq_mul,mul_one,
      Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hs] at ht
  rw [mul_assoc (packCost d),mul_assoc (packCost d)] 
  refine le_trans ?_ (mul_le_mul' le_rfl ht)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun R => ?_
  by_cases hr : w R = 0
  · simp [hr]
  have hl := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ zero_le_one (h R hr) 2)
  rw [one_pow,ENNReal.ofReal_one,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)] at hl
  rw [mul_left_comm (packCost d)]
  exact le_mul_of_one_le_right bot_le hl

end
end PolydiscLean
