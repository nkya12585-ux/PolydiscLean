import PolydiscLean.ArcLift
open MeasureTheory Set AddCircle
open scoped ENNReal
namespace PolydiscLean

theorem circle_shift (a : ℝ) (n : ℤ) : ((a+(n:ℝ):ℝ) : Circle1) = (a : Circle1) := by
  rw [AddCircle.coe_add]
  have e : ((n:ℝ) : Circle1) = 0 := (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩
  rw [e,add_zero]

theorem arc_shift (a t : ℝ) (n : ℤ) : circleArc (a+(n:ℝ)) t = circleArc a t := by
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y-(n:ℝ),⟨by linarith [hy.1],by linarith [hy.2]⟩,by
      have h := circle_shift (y-(n:ℝ)) n
      rwa [sub_add_cancel,eq_comm] at h⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y+(n:ℝ),⟨by linarith [hy.1],by linarith [hy.2]⟩,circle_shift y n⟩

noncomputable def expandedArc (a t c : ℝ) : Set Circle1 :=
  ((↑) : ℝ → Circle1) '' Icc (a-min (c*t) 1 / 2) (a+min (c*t) 1 / 2)

theorem lifted_expanded_bound (f : Circle1 → ℂ) {a x t c : ℝ}
    (ht : 0 < t) (hc : 1 ≤ c) (ht1 : t ≤ 1) (hx : x ∈ Ioc (0:ℝ) 1)
    (h : (x : Circle1) ∈ expandedArc a t c)
    (A : ℝ≥0∞) (hA : ∀ u ∈ circleArc a t, A ≤ ‖f u‖ₑ) :
    A ≤ ENNReal.ofReal (2*c) * centeredMax (cutLift f) x := by
  obtain ⟨y,hy,e⟩ := h
  have hz : ((x-y:ℝ) : Circle1) = 0 := by rw [AddCircle.coe_sub,e,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  have hn' : (n:ℝ) = x-y := by simpa using hn
  have hxr : |x-(a+(n:ℝ))| ≤ min (c*t) 1 / 2 := by
    apply abs_le.mpr
    constructor <;> linarith [hy.1,hy.2]
  exact lifted_arc_bound f ht hc hx rfl ht1 hxr A (by rw [arc_shift]; exact hA)
end PolydiscLean
