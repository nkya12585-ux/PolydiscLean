import PolydiscLean.GlueRealize
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def torusCross (U : Set Circle1) : Set Torus2 :=
  (U ×ˢ univ) ∪ (univ ×ˢ U)

theorem torusCross_connected {U : Set Circle1} (hu : U.Nonempty) :
    IsConnected (torusCross U) := by
  obtain ⟨c,hc⟩ := hu
  let V := fun x : Circle1 => ({x} : Set Circle1) ×ˢ (univ : Set Circle1)
  let H := fun y : Circle1 => (univ : Set Circle1) ×ˢ ({y} : Set Circle1)
  have hv (x) : IsPreconnected (V x) := isPreconnected_singleton.prod isPreconnected_univ
  have hh (y) : IsPreconnected (H y) := isPreconnected_univ.prod isPreconnected_singleton
  have sv (x) (hx : x ∈ U) : V x ⊆ torusCross U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change a = x at ha
    exact Or.inl ⟨ha.symm ▸ hx,hb⟩
  have sh (y) (hy : y ∈ U) : H y ⊆ torusCross U := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    change b = y at hb
    exact Or.inr ⟨ha,hb.symm ▸ hy⟩
  refine ⟨⟨(c,c),Or.inl ⟨hc,mem_univ _⟩⟩,isPreconnected_of_forall (c,c) ?_⟩
  rintro ⟨x,y⟩ (h|h)
  · exact ⟨V x ∪ H c,union_subset (sv x h.1) (sh c hc),Or.inr ⟨mem_univ _,rfl⟩,
      Or.inl ⟨rfl,mem_univ _⟩,IsPreconnected.union (x,c) ⟨rfl,mem_univ _⟩ ⟨mem_univ _,rfl⟩
        (hv x) (hh c)⟩
  · exact ⟨V c ∪ H y,union_subset (sv c hc) (sh y h.2),Or.inl ⟨rfl,mem_univ _⟩,
      Or.inr ⟨mem_univ _,rfl⟩,IsPreconnected.union (c,y) ⟨rfl,mem_univ _⟩ ⟨mem_univ _,rfl⟩
        (hv c) (hh y)⟩

theorem torusConnected_enlarge {V : Set Torus2} (hv : IsOpen V) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Set Torus2, V ⊆ U ∧ IsOpen U ∧ IsConnected U ∧
      haar2.real U ≤ haar2.real V + ε := by
  obtain ⟨A,ha,hd⟩ := TopologicalSpace.exists_countable_dense Circle1
  obtain ⟨U,hs,ho,hm⟩ := A.exists_isOpen_lt_of_lt (μ := haar1) (ENNReal.ofReal (ε/2))
    (by rw [ha.measure_zero haar1]; exact ENNReal.ofReal_pos.mpr (half_pos he))
  have hd' : Dense (torusCross U) := ((hd.mono hs).prod dense_univ).mono subset_union_left
  have hc := torusCross_connected (hd.nonempty.mono hs)
  have hu : IsOpen (torusCross U) := (ho.prod isOpen_univ).union (isOpen_univ.prod ho)
  refine ⟨V ∪ torusCross U,subset_union_left,hv.union hu,
    hc.subset_closure subset_union_right (fun x _ => hd' x),?_⟩
  have hμ : haar1.real U < ε/2 := by
    simpa [measureReal_def,ENNReal.toReal_ofReal (half_pos he).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hm
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ?_)
  refine (measureReal_union_le _ _).trans ?_
  simp only [measureReal_def,haar2,Measure.prod_prod,measure_univ,mul_one,one_mul]
  unfold Measure.real at hμ
  linarith

end
end PolydiscLean
