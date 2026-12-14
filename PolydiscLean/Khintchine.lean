import PolydiscLean.MomentCompare
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

theorem variance_nonneg (x : ι → E) : 0 ≤ variance x := sum_nonneg fun _ _ => sq_nonneg _
theorem kh_zero (x : ι → E) (h : variance x = 0) (s : ι → Bool) : walk x s = 0 := by
  apply sum_eq_zero
  intro i _
  have b : ‖x i‖^2 ≤ variance x :=
    single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [← norm_eq_zero,signed_norm]
  nlinarith

theorem khintchine (x : ι → E) (p : ℝ) (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n) :
    (Fintype.card (ι → Bool):ℝ) * variance x ^ (p/2) ≤
      48 * (4:ℝ)^(p/2) * ∑ s, ‖walk x s‖ ^ p ∧
    ∑ s, ‖walk x s‖ ^ p ≤ (1 + khConst n) * (Fintype.card (ι → Bool):ℝ) * variance x ^ (p/2) := by
  have hv := variance_nonneg x
  rcases hv.eq_or_lt with h|h
  · simp [kh_zero x h.symm,← h,Real.zero_rpow hp.ne',Real.zero_rpow (show p/2 ≠ 0 by positivity)]
  let F := fun s => ‖walk x s‖^2 / variance x
  have e (k : ℕ) : ∑ s, F s ^ k = signMoment x (2*k) / variance x ^ k := by
    simp only [F,div_pow,← sum_div,signMoment,pow_mul]
  have u (k : ℕ) : ∑ s, F s ^ k ≤ khConst k * (Fintype.card (ι → Bool):ℝ) := by
    rw [e,div_le_iff₀ (by positivity)]
    exact kh_even x k
  have a : ∑ s, F s = Fintype.card (ι → Bool) := by
    simpa [sign_second,mul_div_cancel_right₀ _ h.ne'] using e 1
  have b : ∑ s, F s ^ 2 ≤ 6 * (Fintype.card (ι → Bool):ℝ) := by
    rw [e,div_le_iff₀ (by positivity)]
    have q := sign_step x 2
    rw [sign_second] at q
    apply q.trans
    push_cast
    exact le_of_eq (by ring)
  have t (s) : F s ^ (p/2) = ‖walk x s‖ ^ p / variance x ^ (p/2) := by
    unfold F
    rw [Real.div_rpow (by positivity) hv,← Real.rpow_natCast_mul (norm_nonneg _)]
    push_cast
    rw [show (2:ℝ)*(p/2)=p by ring]
  obtain ⟨l,r⟩ := compare_sum F (fun s => by unfold F; positivity) a b (p/2)
    (by positivity) n hn (u n)
  simp_rw [t,← sum_div] at l r
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at l
  exact ⟨l,(div_le_iff₀ (by positivity)).mp r⟩
end
end PolydiscLean
