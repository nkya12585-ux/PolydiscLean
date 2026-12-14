import PolydiscLean.TorusCross
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def torusLift (U : Set Torus2) : Set (Torus 2) := {x | (x 0,x 1) ∈ U}

theorem torusLift_open {U : Set Torus2} (hu : IsOpen U) : IsOpen (torusLift U) :=
  hu.preimage ((continuous_apply 0).prodMk (continuous_apply 1))

theorem torusLift_connected {U : Set Torus2} (hu : IsConnected U) : IsConnected (torusLift U) := by
  have he : torusLift U = pairCoord '' U := by
    ext x
    constructor
    · intro hx
      exact ⟨(x 0,x 1),hx,by funext j; fin_cases j <;> rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact hx
  rw [he]
  exact hu.image _ pairCoord_cont.continuousOn

theorem torusLift_mass {U : Set Torus2} (hu : MeasurableSet U) :
    torusMeasure 2 (torusLift U) = haar2 U := by
  have h : MeasurePreserving MeasurableEquiv.finTwoArrow (torusMeasure 2) haar2 :=
    measurePreserving_finTwoArrow haar1
  exact h.measure_preimage hu.nullMeasurableSet

theorem strictArc_side {a : Circle1} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) {z : ℂ}
    (hz : z ∈ strictArcWindow a s) : OpenSide (ball a (s/2)) z := by
  obtain ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨u,s,v,r,hs.1,hs.2.le,Or.inl (circleArc_ball u hs.2.le).symm,hx,
    ⟨hr.1.le,hr.2.le⟩,rfl⟩

theorem strictTent_subset {U V : Set Torus2} (hu : U ⊆ V) :
    strictTent U ⊆ openTent (torusLift V) := by
  rintro w ⟨a,b,s,t,hs,ht,h,hx,hy⟩
  refine ⟨![ball a (s/2),ball b (t/2)],fun x h' => hu (h ⟨h' 0,h' 1⟩),?_⟩
  intro j
  fin_cases j
  · exact strictArc_side hs hx
  · exact strictArc_side ht hy

end
end PolydiscLean
