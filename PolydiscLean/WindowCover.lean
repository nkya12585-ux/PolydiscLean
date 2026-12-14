import PolydiscLean.DyadicWindow
open Set
namespace PolydiscLean
noncomputable section
def angularWindow (A : Set Circle1) (t : ℝ) : Set (Circle1 × ℝ) :=
  {p | p.1 ∈ A ∧ 0 ≤ p.2 ∧ p.2 ≤ t}

theorem dyadic_window_cover {l t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℕ, t ≤ (2:ℝ)⁻¹^n ∧ (2:ℝ)⁻¹^n < 2*t ∧ ∃ k : ℤ,
      angularWindow (((↑) : ℝ → Circle1) '' Icc l (l+t)) t ⊆
        ⋃ j : Fin 3, angularWindow (((↑) : ℝ → Circle1) '' dyadicArcLift n (k+j.val)) ((2:ℝ)⁻¹^n) := by
  obtain ⟨n,hn,hn',k,hk⟩ := dyadic_cover (l := l) ht ht1
  refine ⟨n,hn,hn',k,?_⟩
  rintro ⟨u,d⟩ ⟨⟨x,hx,rfl⟩,hd,htd⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hk hx)
  exact mem_iUnion.mpr ⟨j,⟨⟨x,hj,rfl⟩,hd,htd.trans hn⟩⟩

theorem cut_window_cover {A : Set Circle1} {B : Fin 3 → Set Circle1} {t l s : ℝ}
    (h : angularWindow A t ⊆ ⋃ i, angularWindow (B i) l) (ht : t ≤ s) :
    angularWindow A t ⊆ ⋃ i, angularWindow (B i) (min l s) := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
  exact mem_iUnion.mpr ⟨i,hi.1,hi.2.1,le_min hi.2.2 (hx.2.2.trans ht)⟩
end
end PolydiscLean
