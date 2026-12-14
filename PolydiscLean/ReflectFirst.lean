import PolydiscLean.RadianWindow
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def reflectFirst (w : DiscPoint) : DiscPoint := ![conj (w 0),w 1]

theorem reflectFirst_cont : Continuous reflectFirst := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact Complex.continuous_conj.comp (continuous_apply 0)
  · exact continuous_apply 1

theorem reflectFirst_inv (w) : reflectFirst (reflectFirst w) = w := by
  funext i
  fin_cases i <;> simp [reflectFirst]

theorem reflectFirst_mem {w : DiscPoint} (hw : w ∈ polydisc 2) :
    reflectFirst w ∈ polydisc 2 := by
  intro i
  fin_cases i
  · simpa [reflectFirst] using hw 0
  · exact hw 1

theorem boundaryPoint_neg (x : Circle1) : boundaryPoint (-x) = conj (boundaryPoint x) := by
  simp only [boundaryPoint,fourier_one,toCircle_neg]
  exact Circle.coe_inv_eq_conj _

theorem conj_window {a t : ℝ} {z : ℂ} (hz : z ∈ discWindow a t) :
    conj z ∈ discWindow (-a) t := by
  obtain ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩ := hz
  refine ⟨(-x,r),⟨?_,hr⟩,?_⟩
  · obtain ⟨b,hb,he⟩ := hx
    change (b:Circle1) = x at he
    change b ∈ Icc (a-min (1*t) 1/2) (a+min (1*t) 1/2) at hb
    refine ⟨-b,⟨by linarith [hb.2],by linarith [hb.1]⟩,?_⟩
    rw [AddCircle.coe_neg,he]
  · simp [boundaryPoint_neg]

theorem reflectFirst_box (a t b u : ℝ) :
    reflectFirst ⁻¹' bidiscBox 0 a t b u = bidiscBox 0 (-a) t b u := by
  ext w
  change (conj (w 0) ∈ discWindow a t ∧ w 1 ∈ discWindow b u) ↔
    (w 0 ∈ discWindow (-a) t ∧ w 1 ∈ discWindow b u)
  exact and_congr_left' ⟨fun hx => by simpa using conj_window hx,
    fun hx => by simpa using conj_window hx⟩

theorem reflectFirst_area (μ : Measure DiscPoint) :
    rectangleAreaPower (μ.map reflectFirst) = rectangleAreaPower μ := by
  funext s
  unfold rectangleAreaPower
  simp_rw [Measure.map_apply reflectFirst_cont.measurable (bidiscBox_measurable _ _ _ _ _),
    reflectFirst_box]
  apply le_antisymm
  · exact iSup_le fun a => le_iSup_of_le (-a) le_rfl
  · refine iSup_le fun a => le_iSup_of_le (-a) ?_
    rw [neg_neg]

end
end PolydiscLean


