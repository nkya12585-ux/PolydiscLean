import PolydiscLean.TheoremTwo
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

variable {α : Type} {f g : α → ℝ≥0∞} {q : ℝ}

def schWeak (f : α → ℝ≥0∞) (q : ℝ) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0∞, ⨆ S : Finset α, ⨆ _ : ∀ i ∈ S, t < f i, t ^ q * S.card

theorem schWeak_bound (q : ℝ) {S : Finset α} {t : ℝ≥0∞} (h : ∀ i ∈ S, t < f i) :
    t ^ q * S.card ≤ schWeak f q :=
  le_iSup_of_le t (le_iSup_of_le S (le_iSup_of_le h le_rfl))

theorem schWeak_mono (q : ℝ) (h : ∀ i, f i ≤ g i) : schWeak f q ≤ schWeak g q :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun H =>
    schWeak_bound q (fun i hi => (H i hi).trans_le (h i))

theorem schWeak_le {B : ℝ≥0∞} (hq : 0 < q)
    (h : ∀ t : ℝ≥0∞, 0 < t → t ≠ ∞ → ∀ S : Finset α,
      (∀ i ∈ S, t < f i) → t ^ q * S.card ≤ B) : schWeak f q ≤ B := by
  refine iSup_le fun t => iSup_le fun S => iSup_le fun hs => ?_
  rcases eq_or_ne t 0 with rfl|ht
  · simp [ENNReal.zero_rpow_of_pos hq]
  rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  exact h t (pos_of_ne_zero ht) (ne_top_of_lt (hs i hi)) S hs

theorem schWeak_finite (hq : 0 < q) (hf : schWeak f q ≠ ∞) {t : ℝ≥0∞}
    (ht : 0 < t) : {i | t < f i}.Finite := by
  classical
  by_contra h
  have hh : {i | t < f i}.Infinite := h
  have hu : (⊤ : ℝ≥0∞) ≤ schWeak f q := by
    have hh' (n : ℕ) : t ^ q * n ≤ schWeak f q := by
      obtain ⟨S,hS,he⟩ := hh.exists_subset_card_eq n
      rw [← he]
      exact schWeak_bound q (fun _ hi => hS hi)
    have hl := iSup_le hh'
    rw [← ENNReal.mul_iSup,ENNReal.iSup_natCast,ENNReal.mul_top
      (ENNReal.rpow_pos ht (by obtain ⟨i,hi⟩ := hh.nonempty; exact ne_top_of_lt (show t < f i from hi))).ne'] at hl
    exact hl
  exact hf (top_unique hu)

end
end PolydiscLean

