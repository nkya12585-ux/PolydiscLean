import PolydiscLean.Counterexample.Grouping
open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
theorem depth_mono (B K i : ℕ) : Monotone (depthAt B K i) := by
  intro a b hab
  unfold depthAt
  apply Finset.sup_le
  intro j hj
  obtain ⟨m,h⟩ := mem_filter.mp hj
  exact le_sup (f := Nat.succ) (mem_filter.mpr ⟨m, by omega⟩)

theorem groups_orthogonal {B D : ℕ} (hB : 2*D+2 ≤ B) (K i : ℕ) (c : Digit D → ℂ)
    (S T : Finset Index2) (f g : Index2 → ℂ) (k r : ℕ) (h : k < r)
    (hs : ∀ u ∈ S, max (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = k)
    (ht : ∀ v ∈ T, min (depthAt B K i v.1) (depthAt B K (2^K-1-i) v.2) = r) :
    (∫ z, weight B K i c z * (poly S f z * conj (poly T g z)) ∂haar2) = 0 := by
  apply ordered_pair hB
  intro u hu v hv
  have a := hs u hu
  have b := ht v hv
  constructor
  · by_contra! e
    have := depth_mono B K i e
    omega
  · by_contra! e
    have := depth_mono B K (2^K-1-i) e.le
    omega
end PolydiscLean
