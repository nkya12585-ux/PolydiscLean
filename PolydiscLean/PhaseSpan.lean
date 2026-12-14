import PolydiscLean.PropFinite
import Mathlib.Topology.ContinuousMap.Weierstrass
open Set Polynomial
namespace PolydiscLean
noncomputable section

inductive PhaseSpan (R : ℝ) : (ℝ → ℝ) → Prop
  | kernel (s : ℝ) (hs : 0 < s) (hb : s*R < 1/2) : PhaseSpan R (fun x => 1/(1-s*x))
  | scale {f : ℝ → ℝ} (c : ℝ) (h : PhaseSpan R f) : PhaseSpan R (fun x => c * f x)
  | add {f g : ℝ → ℝ} (h : PhaseSpan R f) (k : PhaseSpan R g) :
      PhaseSpan R (fun x => f x + g x)

def PhaseApprox (R : ℝ) (f : ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ g, PhaseSpan R g ∧ ∀ x, |x| ≤ R → |g x - f x| < ε

namespace PhaseApprox
variable {R : ℝ} {f g : ℝ → ℝ}

theorem exact_span (h : PhaseSpan R f) : PhaseApprox R f :=
  fun _ he => ⟨f,h,fun _ _ => by simpa⟩

theorem add (h : PhaseApprox R f) (k : PhaseApprox R g) :
    PhaseApprox R (fun x => f x + g x) := by
  intro ε he
  obtain ⟨p,hp,hp'⟩ := h _ (half_pos he)
  obtain ⟨q,hq,hq'⟩ := k _ (half_pos he)
  refine ⟨_,hp.add hq,fun x hx => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt (by linarith [hp' x hx,hq' x hx])

theorem scale (h : PhaseApprox R f) (c : ℝ) : PhaseApprox R (fun x => c * f x) := by
  intro ε he
  obtain ⟨p,hp,hp'⟩ := h (ε/(|c|+1)) (by positivity)
  refine ⟨_,hp.scale c,fun x hx => ?_⟩
  rw [← mul_sub,abs_mul]
  have hh := (lt_div_iff₀ (by positivity : 0 < |c|+1)).mp (hp' x hx)
  nlinarith [abs_nonneg (p x - f x)]

theorem one (hr : 0 < R) : PhaseApprox R (fun _ => 1) := by
  intro ε he
  let s := min (1/4) (ε/4) / R
  have hs : 0 < s := by unfold s; positivity
  have h : s*R = min (1/4) (ε/4) := div_mul_cancel₀ _ hr.ne'
  have hs' : s*R < 1/2 := by linarith [min_le_left ((1:ℝ)/4) (ε/4)]
  refine ⟨_,PhaseSpan.kernel s hs hs',fun x hx => ?_⟩
  have h1 : |s*x| ≤ s*R := by rw [abs_mul,abs_of_pos hs]; gcongr
  have h2 : 1/2 < 1-s*x := by linarith [le_abs_self (s*x)]
  rw [div_sub_one (by linarith : 1-s*x ≠ 0),sub_sub_cancel,abs_div,abs_of_pos (by linarith : 0 < 1-s*x)]
  exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith [min_le_right ((1:ℝ)/4) (ε/4)])

theorem x_span (hr : 0 < R) (hf : PhaseSpan R f) : PhaseApprox R (fun x => x * f x) := by
  induction hf with
  | kernel s hs hb =>
    intro ε he
    have h := ((exact_span (PhaseSpan.kernel s hs hb)).add ((one hr).scale (-1))).scale s⁻¹
    obtain ⟨p,hp,hh⟩ := h ε he
    refine ⟨p,hp,fun x hx => ?_⟩
    have hne : 1-s*x ≠ 0 := by nlinarith [le_abs_self x]
    have hid : x * (1/(1-s*x)) = s⁻¹ * (1/(1-s*x) + -1 * 1) := by
      rw [← mul_div_assoc,mul_one,neg_mul,one_mul,← sub_eq_add_neg,div_sub_one hne,sub_sub_cancel,← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ hs.ne',one_mul]
    dsimp only
    rw [hid]
    exact hh x hx
  | scale c h ih =>
    simpa only [mul_left_comm] using ih.scale c
  | add h k ih ik =>
    simp_rw [mul_add]
    exact ih.add ik

theorem x_mul (hr : 0 < R) (h : PhaseApprox R f) : PhaseApprox R (fun x => x * f x) := by
  intro ε he
  obtain ⟨p,hp,hp'⟩ := h (ε/2/R) (by positivity)
  obtain ⟨q,hq,hq'⟩ := x_span hr hp _ (half_pos he)
  refine ⟨q,hq,fun x hx => ?_⟩
  have hh : |x*p x - x*f x| < ε/2 := by
    rw [← mul_sub,abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans_lt ((lt_div_iff₀ hr).mp (hp' x hx))
  exact (abs_sub_le _ (x*p x) _).trans_lt (by linarith [hq' x hx])

theorem polynomial (hr : 0 < R) (p : ℝ[X]) : PhaseApprox R (fun x => p.eval x) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using (one hr).scale a
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial a n h =>
    simp only [eval_mul,eval_pow,eval_X,eval_C] at h ⊢
    simpa only [pow_succ,← mul_assoc,mul_comm] using x_mul hr h

end PhaseApprox
end
end PolydiscLean

