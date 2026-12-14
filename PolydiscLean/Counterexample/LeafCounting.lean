import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
open Finset
namespace PolydiscLean

/-- Zero-based leaves of the depth-k subtree containing i. -/
def block (m i : ℕ) := Ico (i/m*m) (i/m*m+m)

theorem block_mem {m i j : ℕ} (hm : 0 < m) (h : i/m = j/m) :
    i ∈ block m j := by
  rw [block, mem_Ico, ← h]
  constructor
  · exact Nat.div_mul_le_self _ _
  · have a := Nat.mod_lt i hm
    have b := Nat.mod_add_div i m
    rw [Nat.mul_comm m] at b
    omega

/-- At depth k, M,N are indexed by subtree, X,Y by leaf.
The two separation inequalities compare a preceding/following leaf to a subtree. -/
theorem leaf_count (K k L a b : ℕ) (M N X Y : ℕ → ℕ) (S : Finset ℕ)
    (left : ∀ i j, i ∈ S → j ∈ S → i / 2^(K-k) < j / 2^(K-k) →
      4*(L*X i) < M (j / 2^(K-k)))
    (right : ∀ i j, i ∈ S → j ∈ S → i / 2^(K-k) < j / 2^(K-k) →
      4*(L*Y j) < N (i / 2^(K-k)))
    (valid : ∀ i ∈ S, a < L*X i ∧ b < L*Y i) :
    (S.filter fun i => M (i / 2^(K-k)) ≤ 4*a ∨ N (i / 2^(K-k)) ≤ 4*b).card
      ≤ 2 * 2^(K-k) := by
  by_cases hs : S.Nonempty
  · let m := 2^(K-k)
    have hm : 0 < m := Nat.pow_pos (by decide)
    let l := S.min' hs
    let r := S.max' hs
    have hl : l ∈ S := S.min'_mem hs
    have hr : r ∈ S := S.max'_mem hs
    apply le_trans (b := (block m l ∪ block m r).card)
    · apply card_le_card
      intro i hi
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      rw [mem_union]
      rcases h with h|h
      · left
        apply block_mem hm
        apply Nat.le_antisymm _ (Nat.div_le_div_right (S.min'_le i hi))
        by_contra! e
        have u := left l i hl hi e
        have v := (valid l hl).1
        omega
      · right
        apply block_mem hm
        apply Nat.le_antisymm (Nat.div_le_div_right (S.le_max' i hi))
        by_contra! e
        have u := right i r hi hr e
        have v := (valid r hr).2
        omega
    · refine (card_union_le _ _).trans ?_
      simp [block,m] <;> omega
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem common_depth {m L a b : ℕ} {M N X Y : ℕ → ℕ} {S : Finset ℕ}
    (left : ∀ i j, i ∈ S → j ∈ S → i/m < j/m → 4*(L*X i) < M (j/m))
    (right : ∀ i j, i ∈ S → j ∈ S → i/m < j/m → 4*(L*Y j) < N (i/m))
    (valid : ∀ i ∈ S, a < L*X i ∧ b < L*Y i)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    (h : M (i/m) ≤ 4*a ∧ N (i/m) ≤ 4*b) :
    i/m = j/m ∧ M (j/m) ≤ 4*a ∧ N (j/m) ≤ 4*b := by
  have e : i/m = j/m := by
    have v := valid j hj
    rcases lt_trichotomy (i/m) (j/m) with l|l|l
    · have := right i j hi hj l
      omega
    · exact l
    · have := left j i hj hi l
      omega
  exact ⟨e, e ▸ h⟩

end PolydiscLean
