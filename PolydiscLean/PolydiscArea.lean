import PolydiscLean.RadialLimit
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
variable {m : ℕ}
theorem slice_mean_measurable (p : ℝ) (r : Radius) {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) :
    Measurable (fun u => rMean p (slice G u) r) := by
  unfold rMean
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
  exact he.lintegral_prod_right

theorem hardy_slice_identity {p : ℝ} (hp : 0 < p) {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) :
    slicedHardy p G = polyHardy p G := by
  apply le_antisymm _ (poly_le_slice p hg)
  let F := fun n u => rMean p (slice G u) (radii n)
  have hm : ∀ n, Measurable (F n) := fun n => slice_mean_measurable p _ hg
  have hmono : Monotone F :=
    fun _ _ h u => rMean_mono (slice_diff hg u) hp (radii_mono h)
  have e (u) : hardyPower p (slice G u) = ⨆ n, F n u := hardy_seq (slice_diff hg u) hp
  simp_rw [e]
  rw [lintegral_iSup hm hmono]
  apply iSup_le
  intro n
  change (∫⁻ u, ∫⁻ t, ‖slice G u (((radii n).val:ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1 ∂torusMeasure m) ≤ _
  rw [rotation_mean p (radii n) hg]
  exact le_iSup (fun r : Radius => ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m) (radii n)

/-- Scalar eq:area, with normalized Haar and area measures. -/
theorem eq_area {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : ℕ) (G : (Fin n → ℂ) → ℂ),
      DifferentiableOn ℂ G (polydisc n) →
      polyHardy p G ≤ C * (‖G 0‖ₑ ^ p + slicedArea p c G) ∧
      ‖G 0‖ₑ ^ p + slicedArea p c G ≤ C * polyHardy p G := by
  obtain ⟨C,hC,a⟩ := slice_area hp hc
  refine ⟨C,hC,?_⟩
  intro n G hg
  rw [← hardy_slice_identity hp hg]
  exact (a n G hg).2
end PolydiscLean
