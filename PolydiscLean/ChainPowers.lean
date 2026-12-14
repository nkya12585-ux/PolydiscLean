import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set Finset
namespace PolydiscLean
theorem chain_power_step {a b q : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hq : 1 ≤ q) :
    a * b^(q-1) ≤ b^q-(b-a)^q ∧ b^q-(b-a)^q ≤ q*a*b^(q-1) := by
  rcases ha.eq_or_lt with he|ha'
  · simp [← he]
  have hd : 0 ≤ b-a := sub_nonneg.mpr hb
  have hb' := ha'.trans_le hb
  have hq' : 0 ≤ q-1 := by linarith
  have fact (x : ℝ) (hx : 0 ≤ x) : x^q = x*x^(q-1) := by
    rcases hx.eq_or_lt with h|h
    · simp [← h,Real.zero_rpow (show q ≠ 0 by linarith)]
    · conv_lhs => rw [show q = 1+(q-1) by ring,Real.rpow_add h,Real.rpow_one]
  constructor
  · have e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd (by linarith : b-a ≤ b) hq') hd
    rw [← fact (b-a) hd] at e
    rw [fact b hb'.le]
    linarith
  · have hf : Differentiable ℝ (fun x : ℝ => x^q) :=
      fun x => (Real.hasDerivAt_rpow_const (Or.inr hq)).differentiableAt
    obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope _ (by linarith : b-a < b) hf.continuous.continuousOn hf.differentiableOn
    rw [Real.deriv_rpow_const,show b-(b-a)=a by ring] at e
    have k := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hd.trans hx.1.le) hx.2.le hq') (show 0 ≤ q by linarith)
    rw [e] at k
    have l := (div_le_iff₀ ha').mp k
    rwa [mul_right_comm] at l
def chainPrefix (w : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, w j

theorem chain_power_sum (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {q : ℝ}
    (hq : 1 ≤ q) (n : ℕ) :
    (∑ i ∈ range n, w i * (chainPrefix w (i+1))^(q-1)) ≤ (chainPrefix w n)^q ∧
    (chainPrefix w n)^q ≤ q * (∑ i ∈ range n, w i * (chainPrefix w (i+1))^(q-1)) := by
  have hp i : 0 ≤ chainPrefix w i := sum_nonneg fun j _ => hw j
  have he i : chainPrefix w (i+1) = chainPrefix w i + w i := sum_range_succ w i
  induction n with
  | zero => simp [chainPrefix,Real.zero_rpow (show q ≠ 0 by linarith)]
  | succ i ih =>
    have h := chain_power_step (hw i) (show w i ≤ chainPrefix w (i+1) by rw [he]; linarith [hp i]) hq
    have e : chainPrefix w (i+1) - w i = chainPrefix w i := by rw [he]; ring
    rw [e] at h
    rw [sum_range_succ,mul_add]
    exact ⟨by linarith [ih.1,h.1],by linarith [ih.2,h.2]⟩
end PolydiscLean
