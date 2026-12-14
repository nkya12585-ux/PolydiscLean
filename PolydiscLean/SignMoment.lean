import PolydiscLean.SignPair
open Finset
open scoped RealInnerProductSpace
namespace PolydiscLean
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

def signMoment (x : ι → E) (n : ℕ) := ∑ s : ι → Bool, ‖walk x s‖ ^ n
def variance (x : ι → E) := ∑ i, ‖x i‖^2

theorem flip_sum (i : ι) (f : (ι → Bool) → ℝ) : (∑ s, f (flipSign i s)) = ∑ s, f s :=
  Equiv.sum_comp (flip_involution i).toPerm f

theorem sign_second (x : ι → E) :
    signMoment x 2 = Fintype.card (ι → Bool) * variance x := by
  have h (i : ι) : (∑ s, score x 0 i s) = (Fintype.card (ι → Bool):ℝ) * ‖x i‖^2 := by
    have e := sum_congr (s₁ := (univ : Finset (ι → Bool))) rfl
      (fun s _ => score_flip x s i)
    rw [sum_add_distrib,flip_sum,sum_const,card_univ,nsmul_eq_mul] at e
    linarith
  unfold signMoment variance
  simp_rw [← show ∀ s, ∑ i, score x 0 i s = ‖walk x s‖^2 from fun s => score_sum x s 0]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl (fun i _ => h i)

theorem sign_step (x : ι → E) (n : ℕ) :
    signMoment x (n+2) ≤ 2*(n+1:ℝ)*variance x * signMoment x n := by
  have h (i : ι) : (∑ s, score x n i s) ≤ 2*(n+1:ℝ)*‖x i‖^2 * signMoment x n := by
    have e := sum_le_sum (s := (univ : Finset (ι → Bool))) (fun s _ => score_bound x s i n)
    rw [sum_add_distrib,flip_sum,← mul_sum,sum_add_distrib,
      flip_sum i (fun s => ‖walk x s‖^n)] at e
    unfold signMoment
    linarith
  unfold variance
  rw [mul_sum,sum_mul]
  unfold signMoment
  simp_rw [← score_sum x _ n]
  rw [sum_comm]
  exact sum_le_sum (fun i _ => h i)

def khConst : ℕ → ℝ
  | 0 => 1
  | n+1 => 2*(2*n+1:ℝ)*khConst n

theorem kh_even (x : ι → E) (n : ℕ) :
    signMoment x (2*n) ≤ khConst n * Fintype.card (ι → Bool) * variance x ^ n := by
  induction n with
  | zero => simp [khConst,signMoment]
  | succ n ih =>
    rw [Nat.mul_succ]
    have v : 0 ≤ variance x := sum_nonneg (fun _ _ => sq_nonneg _)
    apply (sign_step x (2*n)).trans
    apply (mul_le_mul_of_nonneg_left ih (by positivity)).trans
    rw [khConst]
    push_cast
    exact le_of_eq (by ring)
end
end PolydiscLean
