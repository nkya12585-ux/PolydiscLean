import PolydiscLean.DiscEnvContinuous
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

def discSlide (p : Circle1 → DiscPoint) (f : ℂ → DiscPoint) (z : Torus2) :=
  p z.1 + (f (boundaryPoint z.2) - f 0)

set_option maxHeartbeats 800000 in
theorem discEnv_local {R ε : ℝ} {F g : DiscPoint → ℝ} (hf : Continuous F)
    (hg : Continuous g) {p : Circle1 → DiscPoint} (hp : Continuous p)
    (hr : ∀ x, ‖p x‖ < R) (he : ∀ x, g (p x) = discEnv R F (p x)) (hε : 0 < ε)
    (x : Circle1) :
    ∃ (U : Set Circle1) (f : ℂ → DiscPoint), x ∈ U ∧ IsOpen U ∧ DiscPoly f ∧
      ∀ u ∈ U, (∀ y, ‖discSlide p f (u,y)‖ < R) ∧
        (∫ y, F (discSlide p f (u,y)) ∂haar1) < g (p u) + ε := by
  obtain ⟨f,h,hf'⟩ := discEnv_trial (hr x) F hε
  have hc : Continuous (discSlide p f) :=
    (hp.comp continuous_fst).add ((h.1.diff.continuous.comp
      (continuous_boundaryPoint.comp continuous_snd)).sub continuous_const)
  let V := {z : Torus2 | R ≤ ‖discSlide p f z‖}
  have hv : IsCompact V := (isClosed_le continuous_const hc.norm).isCompact
  let W := {u | (∫ y, F (discSlide p f (u,y)) ∂haar1) < g (p u) + ε}
  have hw : IsOpen W := isOpen_lt (continuous_torus_mean (hf.comp hc))
    ((hg.comp hp).add continuous_const)
  have eq (y) : discSlide p f (x,y) = f (boundaryPoint y) := by
    simp [discSlide,h.2.1,add_comm]
  refine ⟨(Prod.fst '' V)ᶜ ∩ W,f,⟨?_,?_⟩,
    (hv.image continuous_fst).isClosed.isOpen_compl.inter hw,h.1,?_⟩
  · rintro ⟨⟨u,y⟩,hy,hu⟩
    change u = x at hu
    subst u
    exact (not_le.mpr (show ‖discSlide p f (x,y)‖ < R by rw [eq]; exact h.2.2 y)) hy
  · simp only [W,mem_setOf_eq,eq,he]
    exact hf'
  · intro u hu
    exact ⟨fun y => lt_of_not_ge fun hy => hu.1 ⟨(u,y),hy,rfl⟩,hu.2⟩

end
end PolydiscLean

