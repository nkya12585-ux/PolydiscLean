import PolydiscLean.KernelCore
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem disc_boundary_eval {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (hc : ContinuousOn f (closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ₑ ^ p ≤ ENNReal.ofReal (16 / (1-‖z‖)) *
      ∫⁻ u, ‖f (boundaryPoint u)‖ₑ ^ p ∂haar1 := by
  let R : Radius := ⟨(1+‖z‖)/2, by constructor <;> linarith [norm_nonneg z]⟩
  have hr : ‖z‖ < R.val := by dsimp [R]; linarith
  have he : 8/(R.val-‖z‖) = 16/(1-‖z‖) := by
    rw [show R.val-‖z‖ = (1-‖z‖)/2 by dsimp [R]; ring]
    rw [div_div_eq_mul_div]
    norm_num
  rw [← hardyPower_eq_boundary_of_continuousOn hp hf hc,← he]
  exact (disc_evaluation_enorm_le_radial hp hf R hr).trans
    (mul_le_mul' le_rfl (le_iSup (fun r : Radius =>
      ∫⁻ u, ‖f ((r.val : ℂ)*boundaryPoint u)‖ₑ ^ p ∂haar1) R))

theorem disc_pair_eval_rat {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (hc : ContinuousOn f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g unitDisc) (hd : ContinuousOn g (closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) (m n : ℕ) (hn : 0 < n) :
    ‖f z‖ₑ * ‖g z‖ₑ ^ ((m:ℝ)/n) ≤ ENNReal.ofReal (16 / (1-‖z‖)) *
      ∫⁻ u, ‖f (boundaryPoint u)‖ₑ * ‖g (boundaryPoint u)‖ₑ ^ ((m:ℝ)/n) ∂haar1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)⁻¹ := inv_pos.mpr hn'
  have h := disc_boundary_eval hp ((hf.pow n).mul (hg.pow m))
    ((hc.pow n).mul (hd.pow m)) hz
  have he (w : ℂ) : ‖f w ^ n * g w ^ m‖ₑ ^ (n:ℝ)⁻¹ =
      ‖f w‖ₑ * ‖g w‖ₑ ^ ((m:ℝ)/n) := by
    rw [eNorm_mul, eNorm_pow, eNorm_pow, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.rpow_natCast_mul, ← ENNReal.rpow_natCast_mul,
      mul_inv_cancel₀ hn'.ne', ENNReal.rpow_one, div_eq_mul_inv]
  simpa only [Pi.mul_apply, Pi.pow_apply,he] using h

theorem upper_rational_exponents {q : ℝ} (hq : 0 ≤ q) :
    ∃ m n : ℕ → ℕ, (∀ k, 0 < n k) ∧ (∀ k, q ≤ (m k : ℝ) / n k) ∧
      Tendsto (fun k => (m k : ℝ) / n k) atTop (𝓝 q) := by
  let n := fun k : ℕ => k+1
  let m := fun k => ⌈q * n k⌉₊
  have hn (k) : 0 < (n k : ℝ) := by unfold n; positivity
  have hl (k) : q ≤ (m k : ℝ) / n k := (le_div_iff₀ (hn k)).mpr (Nat.le_ceil _)
  refine ⟨m,n,fun _ => Nat.succ_pos _,hl,?_⟩
  have ht : Tendsto (fun k => (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun k => q + (n k : ℝ)⁻¹) atTop (𝓝 q) := by
    simpa using (tendsto_const_nhds (x := q)).add ht.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu hl fun k => ?_
  rw [div_le_iff₀ (hn k),add_mul,inv_mul_cancel₀ (hn k).ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg hq (hn k).le)).le

theorem disc_pair_eval_unit {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (hc : ContinuousOn f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g unitDisc) (hd : ContinuousOn g (closedBall 0 1))
    (hb : ∀ u, ‖g (boundaryPoint u)‖ₑ ≤ 1)
    {z : ℂ} (hz : ‖z‖ < 1) {q : ℝ} (hq : 0 ≤ q) :
    ‖f z‖ₑ * ‖g z‖ₑ ^ q ≤ ENNReal.ofReal (16 / (1-‖z‖)) *
      ∫⁻ u, ‖f (boundaryPoint u)‖ₑ * ‖g (boundaryPoint u)‖ₑ ^ q ∂haar1 := by
  rcases hq.eq_or_lt with h|h
  · subst q
    simpa using disc_boundary_eval (show (0:ℝ) < 1 by norm_num) hf hc hz
  by_cases he : g z = 0
  · simp [he,ENNReal.zero_rpow_of_pos h]
  obtain ⟨m,n,hn,hl,ht⟩ := upper_rational_exponents hq
  have hu : Tendsto (fun k => ‖g z‖ₑ ^ ((m k:ℝ)/n k)) atTop (𝓝 (‖g z‖ₑ ^ q)) := by
    have hh := (Real.continuousAt_const_rpow (b := q) (norm_ne_zero_iff.mpr he)).tendsto.comp ht
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    have ee (x : ℝ) (hx : 0 ≤ x) : ‖g z‖ₑ ^ x = ENNReal.ofReal (‖g z‖ ^ x) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hx]
    rw [ee q hq]
    simp_rw [show ∀ k, ‖g z‖ₑ ^ ((m k:ℝ)/n k) = _ from fun k => ee _ (hq.trans (hl k))]
    exact H
  apply le_of_tendsto' (ENNReal.Tendsto.const_mul hu (Or.inr (eNorm_ne_top : ‖f z‖ₑ ≠ ∞)))
  intro k
  exact (disc_pair_eval_rat hf hc hg hd hz (m k) (n k) (hn k)).trans
    (mul_le_mul' le_rfl (lintegral_mono fun u => mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow_of_exponent_ge (hb u) (hl k))))

theorem disc_pair_eval {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f unitDisc) (hc : ContinuousOn f (closedBall 0 1))
    (hg : DifferentiableOn ℂ g unitDisc) (hd : ContinuousOn g (closedBall 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) {q : ℝ} (hq : 0 ≤ q) :
    ‖f z‖ₑ * ‖g z‖ₑ ^ q ≤ ENNReal.ofReal (16 / (1-‖z‖)) *
      ∫⁻ u, ‖f (boundaryPoint u)‖ₑ * ‖g (boundaryPoint u)‖ₑ ^ q ∂haar1 := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hd
  let M := max B 1
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let G := fun w => g w / (M:ℂ)
  have hb (u) : ‖G (boundaryPoint u)‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_one.mpr
    unfold G
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_le_one hm]
    exact (hB _ (by rw [mem_closedBall_zero_iff, norm_boundaryPoint])).trans (le_max_left _ _)
  have h := disc_pair_eval_unit hf hc (hg.div_const (M:ℂ)) (hd.div_const (M:ℂ)) hb hz hq
  let D := ‖(M:ℂ)‖ₑ ^ q
  have hD : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq eNorm_ne_top
  have he (w) : ‖f w‖ₑ * ‖g w‖ₑ ^ q = (‖f w‖ₑ * ‖G w‖ₑ ^ q) * D := by
    have e : G w * (M:ℂ) = g w := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')
    rw [← e,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ hq,mul_assoc]
  simp_rw [he]
  rw [lintegral_mul_const' _ _ hD,← mul_assoc]
  exact mul_le_mul' h le_rfl

end
end PolydiscLean
