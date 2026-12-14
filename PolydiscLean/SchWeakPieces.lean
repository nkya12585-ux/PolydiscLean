import PolydiscLean.SchWeakPiece
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schWeak_pieces (d : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧
    ∀ {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ], (∀ᵐ w ∂μ, w ∈ polydisc d) →
    schWeak (schCellRatio μ) q ≠ ∞ → ∀ {x : ℝ≥0∞}, 0 < x → x ≠ ∞ →
    ∃ (s : Set (Fin d → ℂ)) (C D : ℝ≥0∞), MeasurableSet s ∧
      SchWeakPiece (μ.restrict s) x q C ∧ SchWeakPiece (μ.restrict sᶜ) x q D ∧
      C+D = L * schWeak (schCellRatio μ) q := by
  obtain ⟨A,B,hA,hB,h⟩ := schWeak_split hq
  obtain ⟨U,hU,hu⟩ := schWeak_piece d (show 0 < q/2 by positivity)
  obtain ⟨V,hV,hv⟩ := schWeak_piece d (show 0 < 2*q by positivity)
  refine ⟨U*A+V*B,ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hU hA,ENNReal.mul_ne_top hV hB⟩,?_⟩
  intro μ _ ho hf x hx hx'
  obtain ⟨s,hs,h₁,h₂⟩ := schWeak_cut μ x
  obtain ⟨h₃,h₄⟩ := h hf (fun i => schRatio_finite i) hx hx'
  refine ⟨s,_,_,hs,hu (ae_restrict_of_ae ho) hx hx' (ENNReal.mul_ne_top hA hf) (h₃ _ h₁),
    hv (ae_restrict_of_ae ho) hx hx' (ENNReal.mul_ne_top hB hf) (h₄ _ h₂),?_⟩
  rw [add_mul,mul_assoc,mul_assoc V]

theorem schWeak_window_merge {d : ℕ} {μ : Measure (Fin d → ℂ)} {s : Set (Fin d → ℂ)}
    (hs : MeasurableSet s) {q : ℝ} {x C D : ℝ≥0∞}
    (h : SchWeakPiece (μ.restrict s) x q C) (k : SchWeakPiece (μ.restrict sᶜ) x q D)
    {S : Finset (SchIndex d)} (hl : ∀ i ∈ S, 3*x < schRatio μ i) :
    x^q * S.card ≤ C+D := by
  classical
  refine schWeak_merge h.1 k.1 hl ?_
  intro A B ha hb
  refine le_trans (card_le_card (show S ⊆ A ∪ B from ?_)) (card_union_le _ _)
  intro i hi
  by_contra hn
  rw [mem_union,not_or] at hn
  have he := hl i hi
  rw [schWeak_restrict hs μ] at he
  apply he.not_ge
  refine (add_le_add (ha i hn.1) (hb i hn.2)).trans ?_
  rw [← two_mul]
  exact mul_le_mul' (by norm_num) le_rfl

end
end PolydiscLean
