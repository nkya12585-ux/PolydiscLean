import PolydiscLean.Counterexample.CrossRank
import PolydiscLean.Counterexample.Orthogonality
namespace PolydiscLean

def pathRank (K i j : ℕ) :=
  let d := min (j+1) K
  preorder d (K-d) (i/2^(K-d)) + (j+1-K)

theorem path_strict (K i j : ℕ) : pathRank K i j < pathRank K i (j+1) := by
  unfold pathRank
  dsimp only
  by_cases h : j+2 ≤ K
  · rw [min_eq_left (by omega : j+1 ≤ K), min_eq_left h,
        Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (by omega : j+1 ≤ K),
        show K-(j+1) = K-(j+2)+1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact child_after _ _ _
  · rw [min_eq_right (by omega : K ≤ j+1), min_eq_right (by omega : K ≤ j+2)]
    omega

def pathFreq (B K i j : ℕ) : ℤ := ↑(B ^ pathRank K i j)

theorem path_pos {B : ℕ} (h : 0 < B) (K i j : ℕ) : 0 < pathFreq B K i j := by
  unfold pathFreq
  exact_mod_cast (Nat.pow_pos h : 0 < B ^ pathRank K i j)

theorem path_step {B D : ℕ} (h : 2*D+2 ≤ B) (K i j : ℕ) :
    (2*(D:ℤ)+2)*pathFreq B K i j ≤ pathFreq B K i (j+1) := by
  unfold pathFreq
  have a : (2*D+2)*B^pathRank K i j ≤ B^pathRank K i (j+1) := by
    calc
      _ ≤ B*B^pathRank K i j := Nat.mul_le_mul_right _ h
      _ = B^(pathRank K i j+1) := by rw [Nat.pow_succ,Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (path_strict K i j)
  exact_mod_cast a

theorem path_no_diagonal {B D : ℕ} (h : 2*D+2 ≤ B) (K i : ℕ) (n : ℕ → ℤ)
    (hb : ∀ j, |n j| ≤ (D:ℤ))
    (x : 0 ≤ wave (pathFreq B K i) n K)
    (y : 0 ≤ -wave (pathFreq B K (2^K-1-i)) n K) :
    ∀ j < K, n j = 0 :=
  no_diagonal _ _ _ (by omega) (path_pos (by omega) K i)
    (path_pos (by omega) K _) (path_step h K i) (path_step h K _) n hb K x y

end PolydiscLean
