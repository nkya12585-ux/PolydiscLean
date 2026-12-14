import PolydiscLean.InnerMean
import Mathlib.Analysis.Calculus.FDeriv.Measurable
open MeasureTheory Metric Real
open scoped ENNReal
namespace PolydiscLean
noncomputable section
theorem shift_geometry (θ : ℝ) (t : Circle1) {c : ℝ} (hc : 7 ≤ c) :
    (fun z => z + shift θ) '' small ⊆ cone c t \ small := by
  rintro _ ⟨z,hz,rfl⟩
  change ‖z‖ < 1/4 at hz
  have h := shift_norm θ
  have h₁ : ‖z + shift θ‖ < 3/4 := by linarith [norm_add_le z (shift θ)]
  have h₂ : 1/4 ≤ ‖z + shift θ‖ := by
    have e := norm_sub_norm_le (shift θ) (-z)
    rw [norm_neg,sub_neg_eq_add,add_comm (shift θ)] at e
    linarith
  refine ⟨⟨show ‖z + shift θ‖ < 1 by linarith,?_⟩,not_lt.mpr h₂⟩
  have ht : ‖boundaryPoint t‖ = 1 := Circle.norm_coe _
  have d := norm_sub_le (z + shift θ) (boundaryPoint t)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1 - ‖z + shift θ‖ by linarith)]

theorem inner_energy {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g unitDisc)
    (t : Circle1) {c : ℝ} (hc : 7 ≤ c) :
    (∫⁻ z in small, ‖deriv g z‖ₑ ^ 2 ∂areaMeasure) ≤
      ∫⁻ z in cone c t \ small, ‖deriv g z‖ₑ ^ 2 ∂areaMeasure := by
  let F := fun z : ℂ => ‖deriv g z‖ₑ ^ 2
  have m : Measurable F := (measurable_deriv g).eNorm.pow_const _
  have ms : MeasurableSet small := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hs : Continuous shift := by unfold shift circleMap; fun_prop
  have hswap : Measurable (Function.uncurry (fun z θ => F (z + shift θ))) :=
    m.comp (continuous_fst.add (hs.comp continuous_snd)).measurable
  have : SFinite angles := by unfold angles; infer_instance
  have : SFinite areaMeasure := by unfold areaMeasure; infer_instance
  have hv : angles Set.univ = ENNReal.ofReal (2*π) := by
    simp [angles,Real.volume_Ioc]
  have a : ‖(2*π)⁻¹‖ₑ * angles Set.univ = 1 := by
    rw [hv,← ofReal_norm,Real.norm_eq_abs,abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  refine (setLIntegral_mono' ms (fun z hz => mean_square hg hz)).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness),lintegral_lintegral_swap hswap.aemeasurable]
  let E := ∫⁻ z in cone c t \ small, F z ∂areaMeasure
  apply le_trans (b := ‖(2*π)⁻¹‖ₑ * ∫⁻ _ : ℝ, E ∂angles)
  · apply mul_le_mul' le_rfl
    apply lintegral_mono
    intro θ
    have mp : MeasurePreserving (fun z => z + shift θ) areaMeasure areaMeasure := by
      have mv := measurePreserving_add_right (volume : Measure ℂ) (shift θ)
      refine ⟨mv.measurable, ?_⟩
      unfold areaMeasure
      rw [Measure.map_smul,mv.map_eq]
      exact mv.measurable.aemeasurable
    change (∫⁻ x in small, F (x + shift θ) ∂areaMeasure) ≤ E
    rw [mp.setLIntegral_comp_emb (Homeomorph.addRight (shift θ)).measurableEmbedding F small]
    exact lintegral_mono' (Measure.restrict_mono (shift_geometry θ t hc) le_rfl) le_rfl
  · rw [lintegral_const,mul_comm E,← mul_assoc,a,one_mul]
end
end PolydiscLean
