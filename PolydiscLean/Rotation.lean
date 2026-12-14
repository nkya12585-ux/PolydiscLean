import PolydiscLean.DiscArea
open MeasureTheory AddCircle
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ}
abbrev Radius := Set.Ioo (0:ℝ) 1
def polyHardy (p : ℝ) (G : (Fin m → ℂ) → ℂ) :=
  ⨆ r : Radius, ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m
instance torus_prob (n : ℕ) : IsProbabilityMeasure (torusMeasure n) := by
  unfold torusMeasure
  infer_instance

theorem ray_rotate (u : Torus m) (t : Circle1) (r : Radius) :
    ray u ((r.val:ℂ) * boundaryPoint t) = ray ((fun _ => t) + u) r.val := by
  funext j
  simp only [ray,Pi.add_apply,boundaryPoint,fourier_one,toCircle_add,Circle.coe_mul,mul_assoc]

theorem rotation_mean (p : ℝ) (r : Radius) {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) :
    (∫⁻ u, ∫⁻ t, ‖slice G u ((r.val:ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1 ∂torusMeasure m) =
      ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m := by
  let F := fun u : Torus m => ‖G (ray u r.val)‖ₑ ^ p
  have h : Continuous (fun u : Torus m => ray u r.val) := by
    apply continuous_pi
    intro j
    exact continuous_const.mul ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
  have hm : Measurable F := by
    have hG : Continuous (fun u : Torus m => G (ray u r.val)) := by
      apply hg.continuousOn.comp_continuous h
      intro u
      apply ray_maps
      change ‖(r.val:ℂ)‖ < 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
      exact r.property.2
    exact hG.measurable.eNorm.pow_const _
  simp only [slice,Function.comp_apply,ray_rotate]
  have he : Measurable (Function.uncurry (fun (u : Torus m) (t : Circle1) => F ((fun _ => t) + u))) :=
    hm.comp ((continuous_pi (fun _ => continuous_snd)).add continuous_fst).measurable
  rw [lintegral_lintegral_swap he.aemeasurable]
  have hi (t : Circle1) : (∫⁻ u : Torus m, F ((fun _ => t) + u) ∂torusMeasure m) =
      ∫⁻ u, F u ∂torusMeasure m := by
    unfold torusMeasure
    exact (measurePreserving_add_left _ (fun _ => t)).lintegral_comp hm
  simp_rw [hi]
  simp [F]

theorem poly_le_slice (p : ℝ) {G : (Fin m → ℂ) → ℂ} (hg : DifferentiableOn ℂ G (polydisc m)) :
    polyHardy p G ≤ ∫⁻ u, hardyPower p (slice G u) ∂torusMeasure m := by
  apply iSup_le
  intro r
  rw [← rotation_mean p r hg]
  exact lintegral_mono fun u => le_iSup (fun s : Radius =>
    ∫⁻ t, ‖slice G u ((s.val:ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1) r
end
end PolydiscLean
