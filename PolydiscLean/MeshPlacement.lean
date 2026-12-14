import PolydiscLean.DyadicWindow
open Set
namespace PolydiscLean
noncomputable section

theorem placed_mesh {l t h : ℝ} (ht : 0 < t) (hh : t ≤ h) (hu : h < 2*t) :
    ∃ k : ℤ, let I := fun j : Fin 3 => Ico (((k+(j.val:ℤ)):ℝ)*h) (((k+(j.val:ℤ)+1):ℝ)*h)
      Icc l (l+t) ⊆ ⋃ j, I j ∧
      ∀ j, (I j ∩ Icc l (l+t)).Nonempty → I j ⊆ Icc (l+t/2-3*t) (l+t/2+3*t) := by
  obtain ⟨k,hk⟩ := three_mesh_intervals (l := l) (ht.trans_le hh) hh
  refine ⟨k,hk,?_⟩
  intro j he x hx
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨h1,h2⟩ := hx
  obtain ⟨h3,h4⟩ := hy
  push_cast at h1 h2 h3 h4
  exact ⟨by linarith [hy'.1],by linarith [hy'.2]⟩
end
end PolydiscLean
