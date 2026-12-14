import PolydiscLean.SchWeakRankSum
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def SchWeakLevel {α : Type} (f : α → ℝ≥0∞) (x : ℝ≥0∞) (q : ℝ) (C : ℝ≥0∞) :=
  ∃ S : Finset α, (∀ i ∉ S, f i ≤ x) ∧ x^q * S.card ≤ C

theorem schWeak_level {α : Type} {f : α → ℝ≥0∞} {p q : ℝ} (hp : 0 < p)
    {x C : ℝ≥0∞} (hx : 0 < x) (hx' : x ≠ ∞) (hC : C ≠ ∞)
    (h : ∑' i, f i ^ p ≤ C * x^(p-q)) : SchWeakLevel f x q C := by
  classical
  have hf := ne_top_of_le_ne_top (ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_ne_zero hx.ne' hx')) h
  have hh := ENNReal.finite_const_le_of_tsum_ne_top hf
    (ε := x^p) (ENNReal.rpow_pos hx hx').ne'
  have ht : {i | x < f i}.Finite := hh.subset fun i hi =>
    ENNReal.rpow_le_rpow (show x < f i from hi).le hp.le
  refine ⟨ht.toFinset,fun i hi => le_of_not_gt fun he => hi (ht.mem_toFinset.mpr he),
    schWeak_count hp hx hx' h (fun i hi => ht.mem_toFinset.mp hi)⟩

theorem schWeak_merge {α β γ : Type} {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {k : γ → ℝ≥0∞}
    {q : ℝ} {x C D : ℝ≥0∞} (hg : SchWeakLevel g x q C) (hk : SchWeakLevel k x q D)
    {S : Finset α} (hs : ∀ i ∈ S, 3*x < f i)
    (h : ∀ A : Finset β, ∀ B : Finset γ, (∀ i ∉ A, g i ≤ x) →
      (∀ i ∉ B, k i ≤ x) → S.card ≤ A.card + B.card) :
    x^q * S.card ≤ C + D := by
  obtain ⟨A,ha,hu⟩ := hg
  obtain ⟨B,hb,hv⟩ := hk
  have hw : (S.card:ℝ≥0∞) ≤ A.card + B.card := by exact_mod_cast h A B ha hb
  refine (mul_le_mul' le_rfl hw).trans ?_
  rw [mul_add]
  exact add_le_add hu hv

theorem schWeak_scale {α : Type} {f : α → ℝ≥0∞} {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
    (h : ∀ x : ℝ≥0∞, 0 < x → x ≠ ∞ → ∀ S : Finset α, (∀ i ∈ S, 3*x < f i) →
      x^q * S.card ≤ C) : schWeak f q ≤ (3:ℝ≥0∞)^q * C := by
  refine schWeak_le hq ?_
  intro t ht ht' S hs
  have he : 3*(t/3) = t := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hl := h (t/3) (ENNReal.div_pos ht.ne' (by norm_num)) (by finiteness) S (by rwa [he])
  refine le_trans ?_ (mul_le_mul' le_rfl hl)
  rw [← mul_assoc,← ENNReal.mul_rpow_of_nonneg _ _ hq.le,he]

end
end PolydiscLean

