import PolydiscLean.SchTwo
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def SchRepresents (T : schHardy d →L[ℂ] Lp ℂ 2 μ) (K : Ω → schHardy d) :=
  ∀ x, ∀ᵐ w ∂μ, T x w = ⟪K w,x⟫_ℂ

theorem schRepresents_of_basis (T : schHardy d →L[ℂ] Lp ℂ 2 μ) (K : Ω → schHardy d)
    (h : ∀ a, ∀ᵐ w ∂μ, T (schBasis a) w = ⟪K w,schBasis a⟫_ℂ) :
    SchRepresents T K := by
  intro x
  let b := schHardyBasis d
  let y := fun a => b.repr x a • b a
  have hs : HasSum y x := b.hasSum_repr x
  have hh (s : Finset (Fin d → ℕ)) :
      ∀ᵐ w ∂μ, T (∑ a ∈ s, y a) w = ⟪K w,∑ a ∈ s, y a⟫_ℂ := by
    rw [map_sum]
    have he (a) : ∀ᵐ w ∂μ, T (y a) w = ⟪K w,y a⟫_ℂ := by
      unfold y
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul (b.repr x a) (T (b a)),h a] with w hw ha
      rw [hw,Pi.smul_apply,inner_smul_right,show b a = schBasis a from schHardyBasis_eq a,ha,smul_eq_mul]
    filter_upwards [Lp.coeFn_fun_finsetSum s (fun a => T (y a)),ae_all_iff.mpr he] with w hw ha
    rw [hw,inner_sum]
    exact Finset.sum_congr rfl fun a _ => ha a
  have ht := T.continuous.continuousAt.tendsto.comp (show
    Tendsto (fun s : Finset (Fin d → ℕ) => ∑ a ∈ s, y a) atTop (𝓝 x) from hs)
  obtain ⟨s,hs',ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  filter_upwards [ha,ae_all_iff.mpr (fun n => hh (s n))] with w hw hw'
  have hl := ((innerSL ℂ (K w)).continuous.tendsto x).comp ((show Tendsto (fun s : Finset (Fin d → ℕ) => ∑ a ∈ s, y a) atTop (𝓝 x) from hs).comp hs')
  exact tendsto_nhds_unique hw (hl.congr' (Eventually.of_forall fun n => (hw' n).symm))

theorem SchRepresents.gram {T U : schHardy d →L[ℂ] Lp ℂ 2 μ}
    {K L : Ω → schHardy d} (ht : SchRepresents T K) (hu : SchRepresents U L)
    (h : ∀ᵐ w ∂μ, ∀ᵐ z ∂μ, ⟪K z,K w⟫_ℂ = ⟪L z,L w⟫_ℂ) :
    T.comp (adjoint T) = U.comp (adjoint U) := by
  have he : ∀ᵐ w ∂μ, T (K w) = U (L w) := by
    filter_upwards [h] with w hw
    apply Lp.ext
    filter_upwards [ht (K w),hw,hu (L w)] with z hz he hz'
    exact hz.trans (he.trans hz'.symm)
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [he,ht (adjoint T x),hu (adjoint U x)] with w hw h1 h2
  rw [comp_apply,comp_apply,h1,h2,adjoint_inner_right,adjoint_inner_right,hw]

end
end PolydiscLean

