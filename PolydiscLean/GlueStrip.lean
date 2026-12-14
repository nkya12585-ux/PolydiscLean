import PolydiscLean.GlueSafe
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def glueStrip (t : ℝ) : Set Torus2 := circleArc t t ×ˢ univ

theorem glueStrip_mass {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    haar2.real (glueStrip t) = t := by
  simp [measureReal_def,glueStrip,haar2,Measure.prod_prod,circleArc_mass t ht',
    ENNReal.toReal_ofReal ht.le]

theorem glueStrip_dist {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) {x : Torus2}
    (hx : x ∈ glueStrip t) : t/2 < ‖x.1‖ ∧ ‖x.1‖ < 2*t := by
  have he : ‖(t : Circle1)‖ = t := by
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa [abs_of_pos ht] using ht'),
      abs_of_pos ht]
  have hh := hx.1
  rw [circleArc_ball _ (by linarith : t ≤ 1),mem_ball,dist_eq_norm] at hh
  have h := abs_norm_sub_norm_le x.1 (t : Circle1)
  rw [he,abs_le] at h
  constructor <;> linarith

theorem glueStrip_valid {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    PairStrip (glueStrip t) := by
  have hu : t ≤ 1 := by linarith
  have ho : IsOpen (glueStrip t) := by
    rw [glueStrip,circleArc_ball t hu]
    exact isOpen_ball.prod isOpen_univ
  refine ⟨ho.measurableSet,by rwa [glueStrip_mass ht hu],by simp [ho.interior_eq],?_⟩
  intro x hx
  have hh : t/2 < ‖(0 : Circle1)‖ := (glueStrip_dist ht ht' hx).1
  rw [norm_zero] at hh
  linarith

theorem glueStrip_small {u : Torus2 → DiscPoint} (hu : Continuous u)
    (h : ∀ y, u (0,y) = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : Torus2, ‖x.1‖ < r → ‖u x‖ ≤ 1/4 := by
  obtain ⟨r,hr,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hu) _ (by norm_num : (0:ℝ) < 1/4)
  refine ⟨r,hr,fun x hx => ?_⟩
  have hh := hc (a := x) (b := (0,x.2)) (by simpa [Prod.dist_eq,hr] using hx)
  simpa [h] using hh.le

end
end PolydiscLean
