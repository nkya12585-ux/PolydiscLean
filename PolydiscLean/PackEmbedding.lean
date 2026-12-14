import PolydiscLean.PackCellEval
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packEmbeddingCost (d : ℕ) (q : ℝ) := schSamplingBound d * packBound d q

theorem packEmbeddingCost_finite (d : ℕ) {q : ℝ} (hq : 0 < q) :
    packEmbeddingCost d q ≠ ∞ :=
  ENNReal.mul_ne_top (by unfold schSamplingBound; finiteness) (packBound_finite d hq)

theorem packEmbedding {μ : Measure (Fin d → ℂ)} (ho : ∀ᵐ w ∂μ, w ∈ polydisc d)
    {q : ℝ} (hq : 1 ≤ q) (hs : schCellSum μ q ≠ ∞) {p : ℝ} (hp : 0 < p)
    {f : (Fin d → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    ∫⁻ w, ‖f w‖ₑ ^ p ∂μ ≤ packEmbeddingCost d q * schCellSum μ q ^ q⁻¹ * polyHardy p f := by
  have h := packData_cont hf hp
  have he := packEstimate (schCellRatio μ) hq hs (g := packData p f)
    (fun u hu => pack_cont_integrable (hu.mul h)) (pack_cont_integrable (h.pow 2))
  rw [packData_power hf hp] at he
  rw [schCell_integral μ ho,packEmbeddingCost,mul_assoc (schSamplingBound d),
    mul_assoc (schSamplingBound d)]
  refine le_trans ?_ (mul_le_mul' le_rfl he)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun R => ?_
  have hm : ∀ᵐ w ∂μ.restrict (schCell R), ‖f w‖ₑ^p ≤
      schSamplingBound d * ENNReal.ofReal ((packAvg (packData p f) R)^2) :=
    (ae_restrict_mem (measurableSet_schCell R)).mono fun _ hw => packCell_eval hf hp hw
  refine (lintegral_mono_ae hm).trans_eq ?_
  rw [setLIntegral_const,schCell_mass]
  ac_rfl

end
end PolydiscLean
