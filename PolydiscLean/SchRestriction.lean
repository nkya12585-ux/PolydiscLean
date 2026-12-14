import PolydiscLean.SchPullback
import PolydiscLean.SchGlue
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)}

def schRestrict (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 (μ.restrict (schCell R)) := by
  let f := fun x : Lp ℂ 2 μ => ((Lp.memLp x).restrict (schCell R)).toLp x
  have he (x : Lp ℂ 2 μ) : ⇑(f x) =ᵐ[μ.restrict (schCell R)] ⇑x :=
    ((Lp.memLp x).restrict (schCell R)).coeFn_toLp
  refine LinearMap.mkContinuous
    ({ toFun := f
       map_add' := ?_
       map_smul' := ?_ } : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 (μ.restrict (schCell R))) 1 ?_
  · intro x y
    apply Lp.ext
    filter_upwards [he (x+y),he x,he y,ae_restrict_of_ae (Lp.coeFn_add x y),
      Lp.coeFn_add (f x) (f y)] with w h hx hy hxy h'
    simp only [Pi.add_apply] at hxy h'
    change f (x+y) w = (f x + f y) w
    rw [h,hxy,h',hx,hy]
  · intro c x
    apply Lp.ext
    filter_upwards [he (c • x),he x,ae_restrict_of_ae (Lp.coeFn_smul c x),
      Lp.coeFn_smul c (f x)] with w h hx hcx h'
    simp only [Pi.smul_apply] at hcx h'
    change f (c • x) w = (c • f x) w
    rw [h,hcx,h',hx]
  · intro x
    change ‖f x‖ ≤ 1 * ‖x‖
    rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (he x)]
    exact ENNReal.toReal_mono (Lp.memLp x).eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem schRestrict_ae (x : Lp ℂ 2 μ) (R : SchIndex d) :
    ⇑(schRestrict μ R x) =ᵐ[μ.restrict (schCell R)] ⇑x :=
  ((Lp.memLp x).restrict (schCell R)).coeFn_toLp

theorem schLp_square (x : Lp ℂ 2 μ) :
    ‖x‖ₑ ^ 2 = ∫⁻ w, ‖x w‖ₑ ^ 2 ∂μ := by
  rw [Lp.eNorm_def,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable x)]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_two] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := ⇑x) (μ := μ)
      (by norm_num : 0 < (2:ℝ≥0∞).toReal)).symm

theorem schRestrict_square (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d) (x : Lp ℂ 2 μ) :
    ∑' R, ‖schRestrict μ R x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  rw [schLp_square,schCell_integral μ hμ]
  refine tsum_congr fun R => ?_
  rw [schLp_square]
  exact lintegral_congr_ae ((schRestrict_ae x R).mono fun w hw => by simp only [hw])

theorem schCell_glue {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (ht : IsCompactOperator T)
    (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) (hl : q ≤ 1)
    {J : SchIndex d → Type} (c : ∀ R, HilbertBasis (J R) ℂ (schHardy d)) :
    schSpectralPower T b (2*q) ≤
      ∑' R, schSpectralPower ((schRestrict μ R).comp T) (c R) (2*q) :=
  hb.glue ht hq hl (schRestrict μ) (schRestrict_square hμ) c

end
end PolydiscLean
