import PolydiscLean.TrigOutput
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def mixMass (k : ℕ) (f : Torus2 → ℂ) := evenMass 0 f + evenMass k f

theorem mixMass_nonneg (k f) : 0 ≤ mixMass k f :=
  add_nonneg (evenMass_nonneg _ _) (evenMass_nonneg _ _)

def mixCost (k : ℕ) := 2*(evenCost 0 + evenCost k)

theorem mixSplit {f g h : Torus2 → ℂ} (k : ℕ)
    (he : ∀ i, evenMass i g + evenMass i h ≤ 2*evenCost i * evenMass i f) :
    mixMass k g + mixMass k h ≤ mixCost k * mixMass k f := by
  unfold mixCost mixMass
  nlinarith [he 0,he k,mul_nonneg (evenCost_pos 0).le (evenMass_nonneg k f),
    mul_nonneg (evenCost_pos k).le (evenMass_nonneg 0 f)]

theorem evenMass_ennreal {f : Torus2 → ℂ} (hf : Continuous f) (k : ℕ) :
    ENNReal.ofReal (evenMass k f) = ∫⁻ x, ‖f x‖ₑ^(2*(k+1)) ∂haar2 := by
  unfold evenMass
  have hi : Integrable (fun x => ‖f x‖^(2*(k+1))) haar2 := compact_integrable (hf.norm.pow _)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => by positivity)]
  exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem trigInput_mix {p : ℝ} (hp : 2 ≤ p) {k : ℕ} (hk : p ≤ (↑(2*(k+1) : ℕ) : ℝ))
    {f : Torus2 → ℂ} (hf : Continuous f) :
    trigInput p f ≤ ENNReal.ofReal (mixMass k f) := by
  rw [mixMass,ENNReal.ofReal_add (evenMass_nonneg _ _) (evenMass_nonneg _ _),
    evenMass_ennreal hf,evenMass_ennreal hf,← lintegral_add_left (hf.measurable.eNorm.pow_const _)]
  refine lintegral_mono fun x => ?_
  rcases le_total ‖f x‖ₑ 1 with h|h
  · refine le_add_of_le_of_nonneg ?_ bot_le
    simpa only [Nat.zero_add,Nat.mul_one,ENNReal.rpow_two] using
      ENNReal.rpow_le_rpow_of_exponent_ge h hp
  · refine le_add_of_nonneg_of_le bot_le ?_
    simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_le_rpow_of_exponent_le h hk

end
end PolydiscLean

