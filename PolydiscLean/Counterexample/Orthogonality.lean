import PolydiscLean.Counterexample.FrequencySeparation
import Mathlib.Data.Finset.Max

open Finset
namespace PolydiscLean

def wave (w n : ℕ → ℤ) (K : ℕ) := ∑ j ∈ range K, n j * w j

theorem last_support (n : ℕ → ℤ) (K : ℕ) (h : ∃ j < K, n j ≠ 0) :
    ∃ k < K, n k ≠ 0 ∧ ∀ w, wave w n K = wave w n (k+1) := by
  let S := (range K).filter fun j => n j ≠ 0
  obtain ⟨j,hj,hn⟩ := h
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,hn⟩⟩
  let k := S.max' hs
  obtain ⟨hk,hne⟩ := mem_filter.mp (S.max'_mem hs)
  have lt : k < K := mem_range.mp hk
  refine ⟨k,lt,hne,fun w => ?_⟩
  symm
  apply sum_subset (range_mono lt)
  intro i hi ho
  have z : n i = 0 := by
    by_contra ne
    have l : i ≤ k := S.le_max' i (mem_filter.mpr ⟨hi,ne⟩)
    exact ho (mem_range.mpr (Nat.lt_succ_of_le l))
  rw [z,zero_mul]

theorem no_diagonal (M N : ℕ → ℤ) (D : ℤ) (hd : 0 ≤ D)
    (hm : ∀ j, 0 < M j) (hn : ∀ j, 0 < N j)
    (sm : ∀ j, (2*D+2)*M j ≤ M (j+1)) (sn : ∀ j, (2*D+2)*N j ≤ N (j+1))
    (n : ℕ → ℤ) (hb : ∀ j, |n j| ≤ D) (K : ℕ)
    (x : 0 ≤ wave M n K) (y : 0 ≤ -wave N n K) :
    ∀ j < K, n j = 0 := by
  intro j hj
  by_contra ne
  obtain ⟨k,_,hk,e⟩ := last_support n K ⟨j,hj,ne⟩
  rw [e M] at x
  rw [e N] at y
  unfold wave at x y
  rcases opposite_signs M N D hd hm hn sm sn n hb k hk with a|a
  · linarith [a.2, hn k]
  · linarith [a.1, hm k]

end PolydiscLean
