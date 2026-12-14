import PolydiscLean.DiscSample
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {X ι : Type} [MetricSpace X] [CompactSpace X] [Fintype ι]

theorem discBumps (K U : ι → Set X) (hk : ∀ i, IsCompact (K i))
    (hu : ∀ i, IsOpen (U i)) (hs : ∀ i, K i ⊆ U i)
    (hd : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ g : ι → X → ℝ, (∀ i, Continuous (g i)) ∧ (∀ i x, g i x ∈ Icc (0:ℝ) 1) ∧
      (∀ i x, x ∈ K i → g i x = 1) ∧ (∀ i x, g i x ≠ 0 → x ∈ U i) ∧
      ∀ x i j, g i x ≠ 0 → g j x ≠ 0 → i = j := by
  classical
  let V := fun i => (U i)ᶜ ∪ ⋃ j : {j // j ≠ i}, K j
  have hc (i) : IsClosed (V i) := (hu i).isClosed_compl.union
    (isClosed_iUnion_of_finite fun j => (hk j.val).isClosed)
  have hh (i) : Disjoint (K i) (V i) := by
    refine Set.disjoint_left.mpr fun x hx h => ?_
    rcases h with h|h
    · exact h (hs i hx)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (hd j.property.symm) hx hj
  choose f hf hz _ hb using fun i => exists_continuous_one_zero_of_isCompact (hk i) (hc i) (hh i)
  let S := fun i x => ∑ j ∈ univ.erase i, f j x
  have hl (i x) : 0 ≤ S i x := sum_nonneg fun j _ => (hb j x).1
  have hle {i j : ι} (h : j ≠ i) (x) : f j x ≤ S i x :=
    single_le_sum (f := fun j => f j x) (fun j _ => (hb j x).1) (mem_erase.mpr ⟨h,mem_univ _⟩)
  let g := fun i x => max (f i x - S i x) 0
  have hp {i x} (h : g i x ≠ 0) : S i x < f i x := by
    by_contra! he
    exact h (max_eq_right (sub_nonpos.mpr he))
  refine ⟨g,fun i => ((f i).continuous.sub (continuous_finsetSum _ fun j _ =>
    (f j).continuous)).max continuous_const,fun i x => ⟨le_max_right _ _,
    max_le (by linarith [(hb i x).2,hl i x]) zero_le_one⟩,?_,?_,?_⟩
  · intro i x hx
    have he : S i x = 0 := sum_eq_zero fun j hj => hz j (show x ∈ V j from Or.inr
      (mem_iUnion.mpr ⟨⟨i,(mem_erase.mp hj).1.symm⟩,hx⟩))
    have h1 : f i x = 1 := hf i hx
    simp [g,h1,he]
  · intro i x h
    by_contra hn
    have he : f i x = 0 := hz i (show x ∈ V i from Or.inl hn)
    linarith [hp h,hl i x]
  · intro x i j hi hj
    by_contra hn
    exact (hp hi).not_ge ((hle hn x).trans ((hp hj).le.trans (hle (Ne.symm hn) x)))

end
end PolydiscLean

