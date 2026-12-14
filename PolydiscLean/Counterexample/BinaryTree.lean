import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Nat.Defs
namespace PolydiscLean

/-- Zero-based block index at depth d with r levels below it. Root rank is zero. -/
def preorder : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, r, i => preorder d (r+1) (i/2) + 1 + (i%2)*(2^(r+1)-1)

theorem child_after (d r i : ℕ) :
    preorder d (r+1) (i/2) < preorder (d+1) r i := by
  rw [preorder]
  omega

theorem rank_gap (d r i j : ℕ) (h : i < j) (hj : j < 2^d) :
    preorder d r i + (2^(r+1)-1) ≤ preorder d r j := by
  induction d generalizing i j r with
  | zero => simp at hj; omega
  | succ d ih =>
    rw [pow_succ] at hj
    rw [preorder,preorder]
    by_cases he : i/2 = j/2
    · have a : i%2 = 0 := by omega
      have b : j%2 = 1 := by omega
      simp [he,a,b]
    · have hh := ih (r+1) (i/2) (j/2) (by omega) (by omega)
      rw [pow_succ _ (r+1)] at hh
      have a : i%2 = 0 ∨ i%2 = 1 := by omega
      have b : j%2 = 0 ∨ j%2 = 1 := by omega
      rcases a with a|a <;> rcases b with b|b <;>
        simp only [a,b,Nat.zero_mul,Nat.one_mul] <;> omega

theorem reverse_gap (d r i j : ℕ) (h : i < j) (hj : j < 2^d) :
    preorder d r (2^d-1-j) + (2^(r+1)-1) ≤ preorder d r (2^d-1-i) :=
  rank_gap _ _ _ _ (by omega) (by omega)

end PolydiscLean
