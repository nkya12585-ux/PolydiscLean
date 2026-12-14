import PolydiscLean.Counterexample.SectorUnion
open Finset MeasureTheory
namespace PolydiscLean
def depthAt (B K i : ℕ) (a : ℤ) : ℕ :=
  ((range K).filter fun j => pathFreq B K i j ≤ 4*a).sup Nat.succ

theorem below_next {B K i r : ℕ} {a : ℤ} (hr : r < K) (h : depthAt B K i a = r) :
    4*a < pathFreq B K i r := by
  by_contra! e
  have m : r ∈ (range K).filter (fun j => pathFreq B K i j ≤ 4*a) :=
    mem_filter.mpr ⟨mem_range.mpr hr,e⟩
  have l : r.succ ≤ depthAt B K i a := le_sup (f := Nat.succ) m
  omega

theorem sector_group {B D : ℕ} (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2)
    (hw : ∀ z, weight B K i c z = (‖weight B K i c z‖ : ℂ))
    (S : Finset Index2) (f : Index2 → ℂ) (hr : r < K)
    (hn : ∀ u ∈ S, 0 ≤ u.1 ∧ 0 ≤ u.2)
    (hg : ∀ u ∈ S, min (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = r) :
    (∫ z, ‖weight B K i c z‖ * ‖poly S f z‖^2 ∂haar2) ≤
      2^(r+1) * ∑ u ∈ S, ‖f u‖^2 := by
  let p := fun u : Index2 => depthAt B K i u.1 = r
  have h₁ : ∀ u ∈ S.filter p, 0 ≤ u.1 ∧ 4*u.1 < pathFreq B K i r := by
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    exact ⟨(hn u a).1, below_next hr b⟩
  have h₂ : ∀ u ∈ S.filter (fun u => ¬p u), 0 ≤ u.2 ∧
      4*u.2 < pathFreq B K (2^K-1-i) r := by
    intro u hu
    obtain ⟨a,b⟩ := mem_filter.mp hu
    have e := hg u a
    unfold p at b
    exact ⟨(hn u a).2, below_next hr (by omega)⟩
  rw [← filter_union_filter_not_eq p S]
  apply sector_union hB K i r c hc hF hw (S.filter p) (S.filter (fun u => ¬p u)) (disjoint_left.mpr (fun _ a b => (mem_filter.mp b).2 (mem_filter.mp a).2)) f
  · intro u a v b
    have := h₁ u a
    have hv := h₁ v b
    rw [abs_eq_max_neg]
    omega
  · intro u a v b
    have := h₂ u a
    have hv := h₂ v b
    rw [abs_eq_max_neg]
    omega
theorem sector_last {B D : ℕ} (K i : ℕ) (c : Digit D → ℂ)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2)
    (hw : ∀ z, weight B K i c z = (‖weight B K i c z‖ : ℂ))
    (S : Finset Index2) (f : Index2 → ℂ) :
    (∫ z, ‖weight B K i c z‖ * ‖poly S f z‖^2 ∂haar2) ≤
      2^(K+1) * ∑ u ∈ S, ‖f u‖^2 := by
  rw [energy_eq _ hw]
  apply bounded_gram _ (show Continuous (weight B K i c) from cont_variable B K i (fun _ => c))
  intro z
  unfold weight
  rw [norm_prod]
  apply le_trans (b := ∏ _j : Fin K, (2:ℝ))
  · exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hF _ _ z)
  · simp only [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem sector_estimate {B D : ℕ} (hB : 2*D+2 ≤ B) (K i r : ℕ) (c : Digit D → ℂ)
    (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ‖∑ m : Digit D, c m *
      char2 (m.val*x) (-(m.val*y)) z‖ ≤ 2)
    (hw : ∀ z, weight B K i c z = (‖weight B K i c z‖ : ℂ))
    (S : Finset Index2) (f : Index2 → ℂ)
    (hn : ∀ u ∈ S, 0 ≤ u.1 ∧ 0 ≤ u.2)
    (hg : ∀ u ∈ S, min (depthAt B K i u.1) (depthAt B K (2^K-1-i) u.2) = r) :
    (∫ z, ‖weight B K i c z‖ * ‖poly S f z‖^2 ∂haar2) ≤
      2^(r+1) * ∑ u ∈ S, ‖f u‖^2 := by
  rcases lt_trichotomy r K with h|h|h
  · exact sector_group hB K i r c hc hF hw S f h hn hg
  · subst r
    exact sector_last K i c hF hw S f
  · have e : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      have b : depthAt B K i u.1 ≤ K := by
        apply Finset.sup_le
        intro j hj
        exact mem_range.mp (mem_filter.mp hj).1
      have := hg u hu
      omega
    subst S
    simp [poly]
end PolydiscLean
