import PolydiscLean.CorWeakAll
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packBase (R : SchIndex d) := sideProduct (fun j => dyadicBase (R j))

theorem packCenter_side (i : DyadicIndex) : OpenSide (schArc i) (schNode i) := by
  have ht := scaleWidth_pos i.1
  refine ⟨dyadicCenter i,scaleWidth i.1,dyadicCenter i,1-scaleWidth i.1,ht,
    scaleWidth_le_one _,Or.inl rfl,⟨dyadicCenter i,⟨by linarith,by linarith⟩,rfl⟩,
    ⟨le_rfl,by linarith⟩,rfl⟩

theorem packCenter_cell (R : SchIndex d) : schCenter R ∈ schCell R := by
  intro j
  let i := R j
  have ht := scaleWidth_pos i.1
  have hy : (dyadicCenter i : Circle1) ∈ schArc i :=
    ⟨dyadicCenter i,⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨⟨((dyadicCenter i : Circle1),1-scaleWidth i.1),
    ⟨schArc_subset i hy,⟨le_rfl,show 1-scaleWidth i.1 ≤ 1 by linarith⟩⟩,rfl⟩,?_⟩
  change scaleWidth (i.1+1) < 1 - ‖schNode i‖
  rw [schNode_norm,show scaleWidth (i.1+1) = scaleWidth i.1/2 by unfold scaleWidth; rw [pow_succ]; ring]
  linarith

theorem packCenter_tent {Ω : Set (Torus d)} {R : SchIndex d} (h : packBase R ⊆ Ω) :
    schCenter R ∈ openTent Ω :=
  ⟨fun j => schArc (R j),fun _ hx => h (fun j => schArc_subset _ (hx j)),fun _ => packCenter_side _⟩

end
end PolydiscLean
