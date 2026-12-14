import PolydiscLean.ConeEnergySigns
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Prod
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean
variable {m : ℕ}

theorem ray_joint : Continuous (fun a : Torus m × ℂ => ray a.1 a.2) := by
  apply continuous_pi
  intro j
  exact continuous_snd.mul ((fourier 1).continuous.comp ((continuous_apply j).comp continuous_fst))

theorem slice_deriv_eq {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) (u : Torus m)
    {z : ℂ} (hz : z ∈ unitDisc) :
    deriv (slice G u) z = fderiv ℂ G (ray u z) (ray u 1) := by
  have op : IsOpen (polydisc m) := by
    have e : polydisc m = ⋂ j : Fin m, {w : Fin m → ℂ | ‖w j‖ < 1} := by ext; simp [polydisc]
    rw [e]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j).norm continuous_const
  have h := (hg _ (ray_maps u hz)).differentiableAt (op.mem_nhds (ray_maps u hz))
  have e : HasDerivAt (ray u) (ray u 1) z := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa [ray] using (hasDerivAt_id z).mul_const (boundaryPoint (u j))
  exact (h.hasFDerivAt.comp_hasDerivAt z e).deriv

theorem cone_energy_measurable {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) (c : ℝ) :
    Measurable (fun a : Torus m × Circle1 => coneEnergyAt c a.1 a.2 G) := by
  let X := (Torus m × Circle1) × ℂ
  let S : Set X := {a | a.2 ∈ cone c a.1.2}
  have hr : Continuous (fun a : X => ray a.1.1 a.2) :=
    ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hd : Measurable (fun a : X => fderiv ℂ G (ray a.1.1 a.2) (ray a.1.1 1)) := by
    have hxy : Measurable (fun a : X => ray a.1.1 1) :=
      (ray_joint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)).measurable
    have hEval : Continuous (fun q : ((Fin m → ℂ) →L[ℂ] ℂ) × (Fin m → ℂ) => q.1 q.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hEval.measurable.comp
      (((measurable_fderiv ℂ G).comp hr.measurable).prodMk hxy)
  have ht : Continuous (fun a : X => boundaryPoint a.1.2) :=
    (fourier 1).continuous.comp (continuous_snd.comp continuous_fst)
  have hs : MeasurableSet S :=
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_snd.sub ht).norm
        (continuous_const.mul (continuous_const.sub continuous_snd.norm)))).measurableSet
  let F : X → ℝ≥0∞ := S.indicator (fun a => ‖fderiv ℂ G (ray a.1.1 a.2) (ray a.1.1 1)‖ₑ ^ 2)
  have hf : Measurable F := (hd.eNorm.pow_const 2).indicator hs
  have e (a : Torus m × Circle1) : (∫⁻ z, F (a,z) ∂areaMeasure) = coneEnergyAt c a.1 a.2 G := by
    change (∫⁻ z, (cone c a.2).indicator
      (fun z => ‖fderiv ℂ G (ray a.1 z) (ray a.1 1)‖ₑ ^ 2) z ∂areaMeasure) = _
    rw [lintegral_indicator (cone_measurable c a.2)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := areaMeasure) (cone_measurable c a.2)] with z hz
    rw [slice_deriv_eq hg a.1 hz.1]
  simp_rw [← e]
  have : SFinite areaMeasure := by unfold areaMeasure; infer_instance
  exact (show Measurable (Function.uncurry (fun a z => F (a,z))) from hf).lintegral_prod_right
end PolydiscLean
