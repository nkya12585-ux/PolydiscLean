import PolydiscLean.CorVanish
open MeasureTheory Set Metric AddCircle
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def discShift (a z : ℂ) := (a-z)/(1-conj a*z)

theorem discShift_zero (a : ℂ) : discShift a 0 = a := by simp [discShift]

theorem discShift_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1-conj a*z ≠ 0 := by
  have h : ‖conj a*z‖ < 1 := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz).trans_lt ha
  exact sub_ne_zero.mpr fun he => by rw [← he,norm_one] at h; exact lt_irrefl _ h

set_option maxHeartbeats 900000 in
theorem discShift_diff {a : ℂ} (ha : ‖a‖ < 1) :
    AnalyticOnNhd ℂ (discShift a) (closedBall 0 1) := by
  intro z hz
  have hn : AnalyticAt ℂ (fun w : ℂ => a-w) z := by fun_prop
  have hd : AnalyticAt ℂ (fun w : ℂ => 1-conj a*w) z := by fun_prop
  exact hn.div hd (discShift_ne ha (z := z) (by simpa using hz))

theorem discShift_norm {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖discShift a z‖ = 1 := by
  have hh : 1-conj a*z = (conj z-conj a)*z := by
    rw [sub_mul,Complex.conj_mul',hz]
    norm_num
  have hp := (norm_pos_iff.mpr (discShift_ne ha hz.le)).ne'
  rw [discShift,norm_div,div_eq_one_iff_eq hp,hh,norm_mul,hz,mul_one,← map_sub,
    RCLike.norm_conj,norm_sub_rev]

def discTurn (a : ℂ) (ha : ‖a‖ < 1) (x : Circle1) : Circle1 :=
  (homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm
    ⟨discShift a (boundaryPoint x),by change discShift a (boundaryPoint x) ∈ sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using discShift_norm ha (norm_boundaryPoint x)⟩

theorem discTurn_apply (a : ℂ) (ha : ‖a‖ < 1) (x : Circle1) :
    boundaryPoint (discTurn a ha x) = discShift a (boundaryPoint x) := by
  unfold discTurn boundaryPoint
  rw [fourier_one,← homeomorphCircle_apply one_ne_zero]
  erw [Homeomorph.apply_symm_apply]

theorem discTurn_continuous (a : ℂ) (ha : ‖a‖ < 1) : Continuous (discTurn a ha) := by
  have hc := (discShift_diff ha).continuousOn.comp_continuous continuous_boundaryPoint
    (fun x => by simp [Metric.mem_closedBall,norm_boundaryPoint])
  exact (homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm.continuous.comp (hc.subtype_mk _)

end
end PolydiscLean




