import PolydiscLean.TrigBand
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section
namespace TrigBand
variable {P : ℤ → ℤ → Prop} {f : Torus2 → ℂ}

theorem split (hf : TrigBand P f) (L : ℤ → ℤ → ℤ) :
    ∃ g h, TrigBand (fun a b => P a b ∧ 0 ≤ L a b) g ∧
      TrigBand (fun a b => P a b ∧ L a b < 0) h ∧ f = fun x => g x - h x := by
  induction hf with
  | zero => exact ⟨_,_,.zero,.zero,by simp⟩
  | atom a b c h =>
    rcases le_or_gt 0 (L a b) with hh|hh
    · exact ⟨_,_,.atom a b c ⟨h,hh⟩,.zero,by simp⟩
    · exact ⟨_,_,.zero,.atom a b (-c) ⟨h,hh⟩,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨g,h,hg,hh,rfl⟩ := ih
    obtain ⟨u,v,hu,hv,rfl⟩ := ik
    exact ⟨_,_,hg.add hu,hh.add hv,by funext x; ring⟩

theorem split_bound (hf : TrigBand P f) (L : ℤ → ℤ → ℤ)
    (hl : ∀ a b c d, L (a+c) (b+d) = L a b + L c d) (hn : ∀ a b, L (-a) (-b) = -L a b)
    (hz : L 0 0 = 0) :
    ∃ g h, TrigBand (fun a b => P a b ∧ 0 ≤ L a b) g ∧
      TrigBand (fun a b => P a b ∧ L a b < 0) h ∧ (f = fun x => g x - h x) ∧
      ∀ k, evenMass k g + evenMass k h ≤ 2*evenCost k * evenMass k f := by
  obtain ⟨g,h,hg,hh,rfl⟩ := hf.split L
  refine ⟨g,h,hg,hh,rfl,fun k => even_orthogonal hg.cont hh.cont ?_⟩
  have h₁ := (hg.mono (Q := fun a b => 0 ≤ L a b) fun _ _ h => h.2).pow k
    (fun a b c d hu hv => by rw [hl]; exact add_nonneg hu hv)
  have h₂ := (hh.mono (Q := fun a b => L a b < 0) fun _ _ h => h.2).pow k
    (fun a b c d hu hv => by rw [hl]; exact add_neg hu hv)
  have h₃ := h₂.star (Q := fun a b => 0 < L a b) (fun a b hu => by rw [hn]; exact neg_pos.mpr hu)
  exact (h₁.mul h₃ (S := fun a b => 0 < L a b)
    (fun a b c d hu hv => by rw [hl]; exact add_pos_of_nonneg_of_pos hu hv)).mean_zero
      (by rw [hz]; exact lt_irrefl _)

end TrigBand
end
end PolydiscLean

