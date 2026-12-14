import PolydiscLean.OpenSide
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem OpenSide.measurable {I : Set Circle1} {z : ℂ} (h : OpenSide I z) : MeasurableSet I := by
  obtain ⟨a,t,_,_,_,_,h,_⟩ := h
  rcases h with rfl|⟨_,rfl⟩
  · exact measurable_circleArc _ _
  · exact MeasurableSet.univ

theorem openSide_mass {I : Set Circle1} {z : ℂ} (h : OpenSide I z) (hz : ‖z‖ < 1) :
    (1:ℝ)/50 ≤ ∫ y in I, discPoisson z y ∂haar1 := by
  obtain ⟨b,hb,hl⟩ := openSide_subarc h hz
  let s := 1-‖z‖
  have hs : 0 < s := sub_pos.mpr hz
  have hs' : s/2 ≤ 1 := by unfold s; linarith [norm_nonneg z]
  have hi : Integrable (discPoisson z) haar1 :=
    (continuous_discPoisson hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ _ in circleArc b (s/2), 1/(25*s) ∂haar1) = 1/50 := by
    rw [setIntegral_const,Measure.real,circleArc_mass _ hs',ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul]
    field_simp
    <;> ring
  rw [← he]
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ (fun x => (discPoisson_pos hz x).le)) (Filter.Eventually.of_forall hb))
  refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn (measurable_circleArc _ _) ?_
  intro y hy
  have hne : 0 < ‖boundaryPoint y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun he => by have := norm_boundaryPoint y; rw [he] at this; linarith))
  rw [discPoisson,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : s ≤ 1-‖z‖^2 := by unfold s; nlinarith [norm_nonneg z]
  have hd : ‖boundaryPoint y-z‖ ≤ 5*s := hl _ hy
  nlinarith [mul_le_mul_of_nonneg_right hh hs.le]

end
end PolydiscLean
