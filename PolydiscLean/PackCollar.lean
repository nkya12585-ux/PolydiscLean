import PolydiscLean.PackEmbedding
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)}

def packTail (μ : Measure (Fin d → ℂ)) (n : ℕ) :=
  μ.restrict (polydiscCollar d (radii n).val)

theorem packTail_le (μ : Measure (Fin d → ℂ)) (n : ℕ) (R : SchIndex d) :
    schCellRatio (packTail μ n) R ≤ schCellRatio μ R :=
  ENNReal.div_le_div_right (Measure.restrict_le_self _) _

theorem packTail_zero {q : ℝ} (hq : 0 < q) (hf : schCellSum μ q ≠ ∞) :
    Tendsto (fun n => schCellSum (packTail μ n) q) atTop (𝓝 0) := by
  refine pack_tail_zero (fun R => schCellRatio μ R ^ q) hf
    (fun n R => schCellRatio (packTail μ n) R ^ q)
    (fun n R => ENNReal.rpow_le_rpow (packTail_le _ _ _) hq.le) ?_
  intro R
  have h (j : Fin d) : ∀ᶠ n in atTop, 1-scaleWidth ((R j).1+1) < (radii n).val :=
    radii_tendsto.eventually (lt_mem_nhds (by linarith [scaleWidth_pos ((R j).1+1)]))
  filter_upwards [eventually_all.mpr h] with n hn
  have he : schCell R ∩ polydiscCollar d (radii n).val = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro w ⟨hw,j,hj⟩
    linarith [(hw j).2,hn j]
  rw [schCellRatio,packTail,Measure.restrict_apply (measurableSet_schCell R),he,measure_empty,
    ENNReal.zero_div,ENNReal.zero_rpow_of_pos hq]

theorem packCollar (ho : ∀ᵐ w ∂μ, w ∈ polydisc d) {q : ℝ} (hq : 1 ≤ q)
    (hf : schCellSum μ q ≠ ∞) {p : ℝ} (hp : 0 < p) :
    collarPolynomialLimit μ p = 0 := by
  have hq' := zero_lt_one.trans_le hq
  have ht := (packTail_zero hq' hf).ennrpow_const q⁻¹
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at ht
  have hl := ENNReal.Tendsto.const_mul ht (Or.inr (packEmbeddingCost_finite d hq'))
  rw [mul_zero] at hl
  refine le_bot_iff.mp (ge_of_tendsto' hl fun n => ?_)
  refine (iInf_le (fun n => polynomialCollarPower μ p (radii n).val) n).trans (iSup_le fun Q => ?_)
  have hn : schCellSum (packTail μ n) q ≠ ∞ := ne_top_of_le_ne_top hf
    (ENNReal.tsum_le_tsum fun R => ENNReal.rpow_le_rpow (packTail_le _ _ _) hq'.le)
  exact (packEmbedding (ae_restrict_of_ae ho) hq hn hp (differentiable_mvPolynomial_eval Q.val)).trans
    (mul_le_of_le_one_right bot_le Q.property)

end
end PolydiscLean
