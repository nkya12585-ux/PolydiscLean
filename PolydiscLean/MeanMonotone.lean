import PolydiscLean.RadialFunction
open MeasureTheory Metric Set Real
namespace PolydiscLean

theorem circle_fubini (L : Circle1 → ℂ → ℝ) (x : ℂ) (r : ℝ)
    (hx : Continuous fun t => L t x)
    (fi : Integrable (Function.uncurry (fun θ t => L t (circleMap x r θ))) (angles.prod haar1))
    (sm : ∀ t, L t x ≤ circleAverage (L t) x r) :
    (∫ t, L t x ∂haar1) ≤ circleAverage (fun w => ∫ t, L t w ∂haar1) x r := by
  have : IsFiniteMeasure angles := by unfold angles; infer_instance
  unfold circleAverage at sm ⊢
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 2*π by positivity)] at sm ⊢
  change _ ≤ (2*π)⁻¹ • ∫ θ, ∫ t, L t (circleMap x r θ) ∂haar1 ∂angles
  rw [integral_integral_swap fi, ← integral_smul]
  apply integral_mono (hx.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · exact fi.integral_prod_right.const_mul ((2*π)⁻¹)
  · exact sm
theorem circle_data (L : Circle1 → ℂ → ℝ) (x R : ℝ)
    (H : ContinuousOn (fun a : ℂ × Circle1 => L a.2 a.1) (closedBall 0 R ×ˢ univ))
    (hsub : closedBall (x:ℂ) |R-x| ⊆ closedBall 0 R) :
    Continuous (fun t => L t x) ∧
    Integrable (Function.uncurry (fun θ t => L t (circleMap x (R-x) θ))) (angles.prod haar1) := by
  let F := fun (θ : ℝ) (t : Circle1) => L t (circleMap x (R-x) θ)
  have hm (θ : ℝ) : circleMap x (R-x) θ ∈ closedBall 0 R :=
    hsub (sphere_subset_closedBall (circleMap_mem_sphere' _ _ _))
  have fc : Continuous (Function.uncurry F) := by
    have u : Continuous (fun a : ℝ × Circle1 => (circleMap x (R-x) a.1,a.2)) :=
      ((continuous_circleMap _ _).comp continuous_fst).prodMk continuous_snd
    have v := H.comp_continuous u (fun a => ⟨hm a.1,trivial⟩)
    exact v
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) R).prod isCompact_univ).exists_bound_of_continuousOn H
  have : IsFiniteMeasure angles := by unfold angles; infer_instance
  have fi : Integrable (Function.uncurry F) (angles.prod haar1) :=
    (integrable_const C).mono' fc.aestronglyMeasurable
      (ae_of_all _ fun a => hC (circleMap x (R-x) a.1,a.2) ⟨hm a.1,trivial⟩)
  have hx' : (x:ℂ) ∈ closedBall (0:ℂ) R := hsub (mem_closedBall_self (abs_nonneg _))
  have cx : Continuous (fun t => L t x) :=
    H.comp_continuous (continuous_const.prodMk continuous_id)
      (show ∀ t : Circle1, ((x:ℂ),t) ∈ closedBall (0:ℂ) R ×ˢ univ from fun _ => ⟨hx',trivial⟩)
  exact ⟨cx,fi⟩

set_option maxHeartbeats 400000 in
theorem rot_submean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p R : ℝ}
    (hp : 0 < p) (hR : R < 1) (x : ℝ) (hx : 0 ≤ x) (h : x < R) :
    rotMean f p x ≤ circleAverage (rotMean f p) x (R-x) := by
  have hsub : closedBall (x:ℂ) |R-x| ⊆ closedBall 0 R := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,abs_of_pos (sub_pos.mpr h)] at hz
    rw [mem_closedBall,dist_zero_right]
    have a := norm_sub_norm_le z (x:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at a
    linarith
  have sub (z : ℂ) (hz : z ∈ closedBall (x:ℂ) |R-x|) (t : Circle1) :
      z * boundaryPoint t ∈ unitDisc := by
    change ‖z * boundaryPoint t‖ < 1
    rw [norm_mul,show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,mul_one]
    exact lt_of_le_of_lt (by simpa [mem_closedBall] using hsub hz) hR
  have sm (t : Circle1) : ‖f (x * boundaryPoint t)‖ ^ p ≤
      circleAverage (fun z => ‖f (z * boundaryPoint t)‖ ^ p) x (R-x) := by
    apply power_submean (f := fun z => f (z * boundaryPoint t)) (sub_pos.mpr h) hp
    intro z hz
    have ht : AnalyticAt ℂ (fun w : ℂ => w * boundaryPoint t) z := by fun_prop
    exact (hf.analyticOnNhd (isOpen_lt continuous_norm continuous_const) _ (sub z hz t)).comp (f := fun w => w * boundaryPoint t) ht
  obtain ⟨cx,fi⟩ := circle_data (fun t w => ‖f (w * boundaryPoint t)‖ ^ p) x R (rot_joint hf hp hR) hsub
  exact circle_fubini (fun t w => ‖f (w * boundaryPoint t)‖ ^ p) x (R-x) cx fi sm

theorem rot_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p : ℝ} (hp : 0 < p)
    {r R : Radius} (h : r ≤ R) : rotMean f p r.val ≤ rotMean f p R.val :=
  radial_max R.property.1 (rot_cont hf hp R.property.2) (rot_radial f p)
    (rot_submean hf hp R.property.2) ⟨r.property.1.le,h⟩
end PolydiscLean
