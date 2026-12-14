import PolydiscLean.Counterexample.BinaryTree
import PolydiscLean.Counterexample.LeafCounting
namespace PolydiscLean

theorem descendant (d r i : ℕ) :
    preorder (d+r) 0 i + 2 ≤ preorder d r (i / 2^r) + 2^(r+1) := by
  induction r generalizing d with
  | zero => simp
  | succ r ih =>
    have t := ih (d+1)
    rw [preorder] at t
    rw [show d+(r+1) = d+1+r by omega, pow_succ _ (r+1), pow_succ _ r,
        ← Nat.div_div_eq_div_mul]
    have a : i / 2^r % 2 = 0 ∨ i / 2^r % 2 = 1 := by omega
    have hp : 0 < 2^r := Nat.pow_pos (by decide)
    rw [pow_succ _ r] at t
    rcases a with a|a <;> rw [a] at t <;> simp only [Nat.zero_mul,Nat.one_mul] at t <;> omega

theorem cross_rank {d r i j : ℕ} (h : i / 2^r < j) (hj : j < 2^d) :
    preorder (d+r) 0 i < preorder d r j := by
  have a := descendant d r i
  have b := rank_gap d r _ _ h hj
  omega

theorem cross_freq {B L x y : ℕ} (hB : 4*L < B) (h : x < y) :
    4*(L*B^x) < B^y := by
  have hb : 0 < B := by omega
  rw [← Nat.mul_assoc, Nat.mul_comm (4*L)]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hB (Nat.pow_pos hb))
    (by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right hb h)

theorem reflection {m n i : ℕ} (hm : 0 < m) (hi : i < n*m) :
    (n*m-1-i)/m = n-1-i/m := by
  have a : i/m < n := (Nat.div_lt_iff_lt_mul hm).mpr hi
  have b := Nat.div_mul_le_self i m
  have c : i < (i/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have e : (n-1-i/m)*m + (i/m+1)*m = n*m := by
    rw [← Nat.add_mul, show n-1-i/m+(i/m+1) = n by omega]
  rw [Nat.add_mul, Nat.one_mul] at c e
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hm,Nat.succ_mul]
    omega
  · rw [Nat.le_div_iff_mul_le hm]
    omega

def freq (B d r i : ℕ) := B ^ preorder d r i
def revFreq (B d r i : ℕ) := freq B d r (2^d-1-i)

theorem concrete_count (B L d r a b : ℕ) (hB : 4*L < B) (S : Finset ℕ)
    (bd : ∀ i ∈ S, i < 2^(d+r))
    (hv : ∀ i ∈ S, a < L*freq B (d+r) 0 i ∧ b < L*revFreq B (d+r) 0 i) :
    (S.filter fun i => freq B d r (i/2^r) ≤ 4*a ∨ revFreq B d r (i/2^r) ≤ 4*b).card
      ≤ 2 * 2^r := by
  have hm : 0 < 2^r := Nat.pow_pos (by decide)
  have bound (i) (hi : i ∈ S) : i < 2^d*2^r := by
    rw [← Nat.pow_add]; exact bd i hi
  have divb (i) (hi : i ∈ S) := (Nat.div_lt_iff_lt_mul hm).mpr (bound i hi)
  have h := leaf_count (d+r) d L a b (freq B d r) (revFreq B d r)
    (freq B (d+r) 0) (revFreq B (d+r) 0) S
  rw [Nat.add_sub_cancel_left] at h
  refine h ?_ ?_ hv
  · intro i j hi hj lt
    exact cross_freq hB (cross_rank lt (divb j hj))
  · intro i j hi hj lt
    unfold revFreq freq
    apply cross_freq hB
    apply cross_rank
    · rw [Nat.pow_add, reflection hm (bound j hj)]
      exact (show ∀ x y n : ℕ, x < y → y < n → n-1-y < n-1-x from by omega) _ _ _ lt (divb j hj)
    · exact (show ∀ x n : ℕ, x < n → n-1-x < n from by omega) _ _ (divb i hi)
end PolydiscLean
