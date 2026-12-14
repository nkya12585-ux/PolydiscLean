import PolydiscLean.DiscProductEval
import Mathlib.Analysis.Normed.Module.HahnBanach
open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 800000 in
theorem disc_pair_local {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (hc : ContinuousOn f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g unitDisc) (hd : ContinuousOn g (closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) {q : ℝ} (hq : 0 ≤ q) :
    let t := 1-‖z‖
    let ξ := boundaryPoint (discAngle z : Circle1)
    ‖f z‖ₑ * ‖g z‖ₑ ^ q ≤ ENNReal.ofReal (64 / t) *
      ∫⁻ u, ‖windowPeak t ξ (boundaryPoint u) 2‖ₑ *
        (‖f (boundaryPoint u)‖ₑ * ‖g (boundaryPoint u)‖ₑ ^ q) ∂haar1 := by
  intro t ξ
  have ht : 0 < t := sub_pos.mpr hz
  have ht1 : t ≤ 1 := sub_le_self _ (norm_nonneg _)
  have hξ : ‖ξ‖ = 1 := norm_boundaryPoint _
  let P := fun w => windowPeak t ξ w 2
  have hp : DifferentiableOn ℂ P (closedBall 0 1) := by
    have hne : ∀ w ∈ closedBall (0:ℂ) 1, windowDenom t ξ w ≠ 0 := fun w hw =>
      norm_pos_iff.mp (ht.trans_le (window_denom_lower ht ht1 hξ (mem_closedBall_zero_iff.mp hw)))
    have ha : DifferentiableOn ℂ (fun _ : ℂ => (t:ℂ)) (closedBall 0 1) := by fun_prop
    have hb : DifferentiableOn ℂ (fun w => windowDenom t ξ w) (closedBall 0 1) := by
      unfold windowDenom
      fun_prop
    exact (ha.div hb hne).pow 2
  have hpu := hp.mono (show unitDisc ⊆ closedBall (0:ℂ) 1 from fun _ h =>
    mem_closedBall_zero_iff.mpr (le_of_lt h))
  have hl : ENNReal.ofReal (1/4) ≤ ‖P z‖ₑ := by
    have h := windowPeak_near_origin_value hz 2
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (by norm_num : (1:ℝ)/4 ≤ (1/2:ℝ)^2).trans h
  have H := disc_pair_eval (hpu.mul hf) (hp.continuousOn.mul hc) hg hd hz hq
  simp only [Pi.mul_apply,eNorm_mul,mul_assoc] at H
  have he : ENNReal.ofReal (64/t) = 4 * ENNReal.ofReal (16/t) := by
    rw [show (64:ℝ)/t = 4*(16/t) by ring, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [he,mul_assoc]
  refine le_trans ?_ (mul_le_mul' (le_refl (4:ℝ≥0∞)) H)
  rw [← mul_assoc]
  have hu : (1:ℝ≥0∞) ≤ 4 * ‖P z‖ₑ := by
    refine le_trans ?_ (mul_le_mul' (le_refl (4:ℝ≥0∞)) hl)
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact (one_mul _).symm.le.trans (mul_le_mul' hu le_rfl)

theorem disc_pair_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ℂ} {g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℂ} (hz : ‖z‖ < 1) {q : ℝ} (hq : 0 ≤ q) :
    let t := 1-‖z‖
    let ξ := boundaryPoint (discAngle z : Circle1)
    ‖f z‖ₑ * ‖g z‖ₑ ^ q ≤ ENNReal.ofReal (64 / t) *
      ∫⁻ u, ‖windowPeak t ξ (boundaryPoint u) 2‖ₑ *
        (‖f (boundaryPoint u)‖ₑ * ‖g (boundaryPoint u)‖ₑ ^ q) ∂haar1 := by
  intro t ξ
  obtain ⟨l,hl,he⟩ := exists_dual_vector'' ℂ (g z)
  have hd := l.differentiable.comp hg
  have h := disc_pair_local hf.differentiableOn hf.continuous.continuousOn
    hd.differentiableOn hd.continuous.continuousOn hz hq
  have heq : ‖(l ∘ g) z‖ₑ = ‖g z‖ₑ := by
    rw [Function.comp_apply,he,← ofReal_norm,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),ofReal_norm]
  rw [heq] at h
  refine h.trans (mul_le_mul' le_rfl (lintegral_mono fun u =>
    mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ hq))))
  rw [← ofReal_norm,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((l.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hl))

end
end PolydiscLean


