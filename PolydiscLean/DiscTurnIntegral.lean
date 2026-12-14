import PolydiscLean.DiscTurnFourier
open MeasureTheory Set AddCircle
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def circleFunctional (u : Circle1 → Circle1) (hu : Continuous u)
    (w : Circle1 → ℝ) (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (hm : ∫ x, w x ∂haar1 = 1) : C(Circle1,ℂ) →L[ℂ] ℂ := by
  have hi (f : C(Circle1,ℂ)) : Integrable (fun x => w x • f (u x)) haar1 :=
    (hw.smul (f.continuous.comp hu)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(Circle1,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, w x • f (u x) ∂haar1
      map_add' := fun f g => by simp only [ContinuousMap.add_apply,smul_add,integral_add (hi f) (hi g)]
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_comm _ c,integral_smul] }
  refine L.mkContinuous 1 ?_
  intro f
  change ‖∫ x, w x • f (u x) ∂haar1‖ ≤ 1 * ‖f‖
  refine (norm_integral_le_integral_norm _).trans ?_
  have hw' := hw.integrable_of_hasCompactSupport (μ := haar1) (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, w x * ‖f‖ ∂haar1) = 1 * ‖f‖ := by rw [integral_mul_const,hm]
  refine le_trans ?_ he.le
  refine integral_mono (hi f).norm (hw'.mul_const _) fun x => ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp x)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hp x)

theorem discTurn_integral {a : ℂ} (ha : ‖a‖ < 1) (f : C(Circle1,ℂ)) :
    (∫ x, f (discTurn a ha x) ∂haar1) = ∫ x, discPoisson a x • f x ∂haar1 := by
  let L := circleFunctional (discTurn a ha) (discTurn_continuous _ _) (fun _ => 1)
    continuous_const (fun _ => zero_le_one) (by simp)
  let M := circleFunctional id continuous_id (discPoisson a) (continuous_discPoisson ha)
    (fun x => (discPoisson_pos ha x).le) (discPoisson_mass ha)
  have he (g : C(Circle1,ℂ)) : L g = ∫ x, g (discTurn a ha x) ∂haar1 := by
    change (∫ x, (1:ℝ) • g (discTurn a ha x) ∂haar1) = _
    simp
  have hm : (Submodule.span ℂ (Set.range (@fourier (1:ℝ)))).topologicalClosure ≤
      (L-M).ker := by
    suffices h : Submodule.span ℂ (Set.range (@fourier (1:ℝ))) ≤ (L-M).ker from
      closure_minimal h (L-M).isClosed_ker
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n,rfl⟩
    change L (fourier n) - M (fourier n) = 0
    rw [sub_eq_zero,he]
    exact discTurn_fourier ha n
  rw [span_fourier_closure_eq_top] at hm
  have hh := hm (show f ∈ (⊤ : Submodule ℂ C(Circle1,ℂ)) from trivial)
  change L f - M f = 0 at hh
  rw [sub_eq_zero,he] at hh
  exact hh

end
end PolydiscLean

