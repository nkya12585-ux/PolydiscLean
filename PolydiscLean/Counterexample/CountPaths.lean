import PolydiscLean.Counterexample.GroupOrder
open Finset
namespace PolydiscLean

def validLeaves (B L K a b : ℕ) := (range (2^K)).filter fun i =>
  a < L*freq B K 0 i ∧ b < L*revFreq B K 0 i

theorem depth_bound (B K i : ℕ) (a : ℤ) : depthAt B K i a ≤ K := by
  apply Finset.sup_le
  intro j hj
  exact mem_range.mp (mem_filter.mp hj).1

theorem threshold {B : ℕ} (hb : 0 < B) (d r i a : ℕ) :
    d+1 ≤ depthAt B (d+1+r) i a ↔ freq B (d+1) r (i/2^r) ≤ 4*a := by
  have e : pathFreq B (d+1+r) i d = (freq B (d+1) r (i/2^r) : ℤ) := by
    simp [pathFreq,pathRank,freq,
      show d+1-(d+1+r)=0 by omega]
  conv_rhs => rw [← Int.ofNat_le, ← e]
  push_cast
  constructor
  · intro h
    by_contra! hn
    have l : depthAt B (d+1+r) i a ≤ d := by
      apply Finset.sup_le
      intro j hj
      have m := (mem_filter.mp hj).2
      by_contra! x
      have mono : Monotone (pathRank (d+1+r) i) := (strictMono_nat_of_lt_succ (path_strict _ _)).monotone
      have q : pathFreq B (d+1+r) i d ≤ pathFreq B (d+1+r) i j := by
        exact Int.ofNat_le.mpr (Nat.pow_le_pow_right hb (mono (by omega)))
      omega
    omega
  · intro h
    have m : d ∈ (range (d+1+r)).filter (fun j => pathFreq B (d+1+r) i j ≤ 4*(a:ℤ)) :=
      mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    exact le_sup (f := Nat.succ) m
theorem rev_threshold {B : ℕ} (hb : 0 < B) (d r i b : ℕ) (hi : i < 2^(d+1+r)) :
    d+1 ≤ depthAt B (d+1+r) (2^(d+1+r)-1-i) b ↔ revFreq B (d+1) r (i/2^r) ≤ 4*b := by
  rw [threshold hb]
  rw [Nat.pow_add] at hi ⊢
  rw [reflection (by positivity) hi]
  rfl

def low (B K a b i : ℕ) := min (depthAt B K i a) (depthAt B K (2^K-1-i) b)
def high (B K a b i : ℕ) := max (depthAt B K i a) (depthAt B K (2^K-1-i) b)
theorem concrete_common (B L d r a b : ℕ) (hB : 4*L < B) (S : Finset ℕ)
    (bd : ∀ i ∈ S, i < 2^(d+r))
    (hv : ∀ i ∈ S, a < L*freq B (d+r) 0 i ∧ b < L*revFreq B (d+r) 0 i)
    {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S)
    (h : freq B d r (i/2^r) ≤ 4*a ∧ revFreq B d r (i/2^r) ≤ 4*b) :
    freq B d r (j/2^r) ≤ 4*a ∧ revFreq B d r (j/2^r) ≤ 4*b := by
  have hm : 0 < 2^r := Nat.pow_pos (by decide)
  have bound (i) (hi : i ∈ S) : i < 2^d*2^r := by
    rw [← Nat.pow_add]; exact bd i hi
  have divb (i) (hi : i ∈ S) := (Nat.div_lt_iff_lt_mul hm).mpr (bound i hi)
  refine (common_depth (m := 2^r) (M := freq B d r) (N := revFreq B d r)
    ?_ ?_ hv hi hj h).2
  · intro i j hi hj lt
    exact cross_freq hB (cross_rank lt (divb j hj))
  · intro i j hi hj lt
    unfold revFreq freq
    apply cross_freq hB
    apply cross_rank
    · rw [Nat.pow_add, reflection hm (bound j hj)]
      exact (show ∀ x y n : ℕ, x < y → y < n → n-1-y < n-1-x from by omega) _ _ _ lt (divb j hj)
    · exact (show ∀ x n : ℕ, x < n → n-1-x < n from by omega) _ _ (divb i hi)

variable {B L K a b i j : ℕ}
theorem low_le (hB : 4*L < B) (hi : i ∈ validLeaves B L K a b)
    (hj : j ∈ validLeaves B L K a b) : low B K a b i ≤ low B K a b j := by
  have hb : 0 < B := by omega
  have m : low B K a b i ≤ K := le_trans (min_le_left _ _) (depth_bound _ _ _ _)
  generalize he : low B K a b i = k at *
  cases k with
  | zero => exact Nat.zero_le _
  | succ d =>
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le m
    have bd : ∀ x ∈ validLeaves B L (d+1+r) a b, x < 2^(d+1+r) :=
      fun x hx => mem_range.mp (mem_filter.mp hx).1
    have ha := le_of_eq he.symm
    unfold low at ha ⊢
    rw [le_min_iff,threshold hb,rev_threshold hb _ _ _ _ (bd i hi)] at ha
    rw [le_min_iff,threshold hb,rev_threshold hb _ _ _ _ (bd j hj)]
    exact concrete_common B L _ _ a b hB _ bd (fun x hx => (mem_filter.mp hx).2) hi hj ha

theorem high_count (hB : 4*L < B) (k : ℕ) :
    ((validLeaves B L K a b).filter fun i => high B K a b i = k).card ≤ 2*2^(K-k) := by
  have hb : 0 < B := by omega
  have bd : ∀ x ∈ validLeaves B L K a b, x < 2^K :=
    fun x hx => mem_range.mp (mem_filter.mp hx).1
  by_cases hk : k ≤ K
  · cases k with
    | zero =>
      apply le_trans (card_le_card (filter_subset _ _))
      unfold validLeaves
      apply le_trans (card_le_card (filter_subset _ _))
      rw [card_range,Nat.sub_zero]
      omega
    | succ d =>
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [Nat.add_sub_cancel_left]
      refine le_trans (card_le_card ?_) (concrete_count B L _ _ a b hB _ bd
        (fun x hx => (mem_filter.mp hx).2))
      intro x hx
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hx,?_⟩
      rw [← threshold hb,← rev_threshold hb _ _ _ _ (bd x hx), ← le_max_iff]
      exact le_of_eq e.symm
  · have he : ((validLeaves B L K a b).filter fun i => high B K a b i = k) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have e := (mem_filter.mp hx).2
      exact hk (e ▸ (show high B K a b x ≤ K from max_le (depth_bound _ _ _ _) (depth_bound _ _ _ _)))
    simp [he]
theorem freq_order (hb : 0 < B) (h : i ≤ j) (hj : j < 2^K) :
    freq B K 0 i ≤ freq B K 0 j := by
  apply Nat.pow_le_pow_right hb
  rcases h.eq_or_lt with e|e
  · exact e ▸ le_rfl
  · exact le_trans (Nat.le_add_right _ _) (rank_gap K 0 i j e hj)

theorem countpaths (B L K a b : ℕ) (hB : 4*L < B) :
    (∀ i ∈ validLeaves B L K a b, ∀ j ∈ validLeaves B L K a b,
      ∀ x : ℕ, i ≤ x → x ≤ j → x ∈ validLeaves B L K a b) ∧
    (∀ i ∈ validLeaves B L K a b, ∀ j ∈ validLeaves B L K a b,
      low B K a b i = low B K a b j) ∧
    ∀ k, ((validLeaves B L K a b).filter fun i => high B K a b i = k).card ≤ 2*2^(K-k) := by
  refine ⟨?_, fun _ hi _ hj => le_antisymm (low_le hB hi hj) (low_le hB hj hi), high_count hB⟩
  intro i hi j hj x l u
  have hb : 0 < B := by omega
  have bj := mem_range.mp (mem_filter.mp hj).1
  have bx := lt_of_le_of_lt u bj
  refine mem_filter.mpr ⟨mem_range.mpr bx, ?_, ?_⟩
  · exact lt_of_lt_of_le (mem_filter.mp hi).2.1 (Nat.mul_le_mul_left L (freq_order hb l bx))
  · apply lt_of_lt_of_le (mem_filter.mp hj).2.2
    unfold revFreq
    exact Nat.mul_le_mul_left L (freq_order hb (by omega) (by omega))

end PolydiscLean
