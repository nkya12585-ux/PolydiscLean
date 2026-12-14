import PolydiscLean.TrigPoisson
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def orientation (d : Bool) (w : DiscPoint) : DiscPoint := if d then reflectFirst w else w
def orientAngle (d : Bool) (x : Torus2) : Torus2 := if d then (-x.1,x.2) else x
def oriented (d : Bool) (a : ℤ) := if d then a ≤ 0 else 0 ≤ a

theorem orientation_cont (d) : Continuous (orientation d) := by
  cases d
  · exact continuous_id
  · exact reflectFirst_cont

theorem orientation_point (d x) :
    orientation d (pairPoint x) = pairPoint (orientAngle d x) := by
  cases d
  · rfl
  · simp [orientation,orientAngle,reflectFirst,pairPoint,boundaryPoint_neg]

theorem orientAngle_preserving (d) : MeasurePreserving (orientAngle d) haar2 haar2 := by
  cases d
  · exact MeasurePreserving.id _
  · exact (Measure.measurePreserving_neg haar1).prod (MeasurePreserving.id haar1)

theorem signedPower_orient {d : Bool} {a : ℤ} (ha : oriented d a) (w : DiscPoint) :
    signedPower a (w 0) = (orientation d w 0)^a.natAbs := by
  cases d
  · exact if_pos (show 0 ≤ a from ha)
  · rcases (show a ≤ 0 from ha).eq_or_lt with rfl|h
    · simp [signedPower]
    · exact if_neg (not_le.mpr h)

theorem trig_repr {d : Bool} {f : Torus2 → ℂ}
    (hf : TrigBand (fun a b => oriented d a ∧ 0 ≤ b) f) :
    ∃ Q : DiscTest, (∀ x, f x = MvPolynomial.eval (orientation d (pairPoint x)) Q) ∧
      ∀ w ∈ polydisc 2, trigPoisson f w = MvPolynomial.eval (orientation d w) Q := by
  induction hf with
  | zero => exact ⟨0,by simp,by simp [trigPoisson]⟩
  | add h k ih ik =>
    obtain ⟨P,hp,he⟩ := ih
    obtain ⟨Q,hq,hd⟩ := ik
    exact ⟨P+Q,fun x => by simp only [hp,hq,map_add],fun w hw => by
      rw [trigPoisson_add hw h.cont k.cont,he w hw,hd w hw,map_add]⟩
  | atom a b c h =>
    have hb (w : DiscPoint) : signedPower b (w 1) = (orientation d w 1)^b.natAbs := by
      rw [signedPower,if_pos h.2]
      cases d <;> rfl
    refine ⟨MvPolynomial.C c * (MvPolynomial.X 0^a.natAbs * MvPolynomial.X 1^b.natAbs),?_,?_⟩
    · intro x
      simp only [char2,signedPower_fourier]
      change c * (signedPower a (pairPoint x 0) * signedPower b (pairPoint x 1)) = _
      simp only [signedPower_orient h.1,hb,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X]
    · intro w hw
      rw [trigPoisson_atom _ _ _ hw]
      simp only [signedPower_orient h.1,hb,map_mul,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X]

end
end PolydiscLean

