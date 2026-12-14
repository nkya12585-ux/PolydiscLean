import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def signed (x : ι → E) (s : ι → Bool) (i : ι) := if s i then x i else -x i
def walk (x : ι → E) (s : ι → Bool) := ∑ i, signed x s i

theorem signed_norm (x : ι → E) (s : ι → Bool) (i : ι) :
    ‖signed x s i‖ = ‖x i‖ := by unfold signed; split <;> simp

variable [DecidableEq ι]
def flipSign (i : ι) (s : ι → Bool) (j : ι) := if j = i then !(s j) else s j
theorem flip_involution (i : ι) : Function.Involutive (flipSign i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [flipSign,h]

theorem signed_flip (x : ι → E) (s : ι → Bool) (i : ι) :
    signed x (flipSign i s) i = - signed x s i := by
  cases h : s i <;> simp [signed,flipSign,h]

theorem walk_sub (x : ι → E) (s : ι → Bool) (i : ι) :
    walk x s - walk x (flipSign i s) = signed x s i + signed x s i := by
  unfold walk
  rw [← sum_sub_distrib,sum_eq_single i]
  · rw [signed_flip,sub_neg_eq_add]
  · intro j _ h
    simp [signed,flipSign,h]
  · simp

theorem power_gap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    b * |a^n - b^n| ≤ n * |a-b| * max a b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a^(n+1) - b^(n+1) = a^n*(a-b) + b*(a^n-b^n) := by ring
    rw [e]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hb).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hb,abs_of_nonneg (pow_nonneg ha n),mul_add,
      ← mul_assoc b (a^n),Nat.cast_succ,pow_succ]
    have q : b * (b * |a^n-b^n|) ≤ max a b * (n * |a-b| * max a b ^ n) :=
      mul_le_mul (le_max_right _ _) ih (by positivity) (by positivity)
    have l : b * a^n ≤ max a b * max a b ^ n :=
      mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ ha (le_max_left _ _) n)
        (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right l (abs_nonneg (a-b))]
end
end PolydiscLean
