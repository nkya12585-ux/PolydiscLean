import PolydiscLean.PairSample
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def pairSlide (u : Torus2 → DiscPoint) (f : ℂ → DiscPoint) (z : Torus2 × Circle1) :=
  u z.1 + (f (boundaryPoint z.2) - f 0)

variable {ι : Type} [Fintype ι] {u : Torus2 → DiscPoint}
    {F : ι → DiscPoint → ℝ} {b : ι → ℝ} {R : ℝ}

def pairGood (u : Torus2 → DiscPoint) (F : ι → DiscPoint → ℝ) (b : ι → ℝ)
    (R : ℝ) (x : Torus2) (f : ℂ → DiscPoint) :=
  (∀ y, ‖pairSlide u f (x,y)‖ < R) ∧ ∀ i, pairAverage (F i ∘ pairSlide u f) x < b i

set_option maxHeartbeats 750000 in
theorem pairGood_local (hu : Continuous u) (hf : ∀ i, Continuous (F i)) {J : Set Torus2}
    {x : Torus2} (hx : x ∈ interior J) {f : ℂ → DiscPoint} (hp : DiscTrial R (u x) f)
    (hb : ∀ i, discMean (F i) f < b i) :
    ∃ U : Set Torus2, x ∈ U ∧ IsOpen U ∧ ∀ z ∈ U, z ∈ J ∧ pairGood u F b R z f := by
  have hc : Continuous (pairSlide u f) :=
    (hu.comp continuous_fst).add ((hp.1.diff.continuous.comp
      (continuous_boundaryPoint.comp continuous_snd)).sub continuous_const)
  let V := {z : Torus2 × Circle1 | R ≤ ‖pairSlide u f z‖}
  have hv : IsCompact V := (isClosed_le continuous_const hc.norm).isCompact
  let W := fun i => {z | pairAverage (F i ∘ pairSlide u f) z < b i}
  have hw (i) : IsOpen (W i) := isOpen_lt (pairAverage_cont ((hf i).comp hc)) continuous_const
  have eq (y) : pairSlide u f (x,y) = f (boundaryPoint y) := by
    simp [pairSlide,hp.2.1]
  refine ⟨interior J ∩ (Prod.fst '' V)ᶜ ∩ ⋂ i, W i,⟨⟨hx,?_⟩,?_⟩,
    (isOpen_interior.inter (hv.image continuous_fst).isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite hw),?_⟩
  · rintro ⟨⟨z,y⟩,hy,hz⟩
    change z = x at hz
    subst z
    exact (not_le.mpr (show ‖pairSlide u f (x,y)‖ < R by rw [eq]; exact hp.2.2 y)) hy
  · refine mem_iInter.mpr fun i => ?_
    simp only [W,mem_setOf_eq,pairAverage,Function.comp_apply,eq]
    exact hb i
  · intro z hz
    exact ⟨interior_subset hz.1.1,fun y => lt_of_not_ge fun hy => hz.1.2 ⟨(z,y),hy,rfl⟩,
      mem_iInter.mp hz.2⟩

end
end PolydiscLean
