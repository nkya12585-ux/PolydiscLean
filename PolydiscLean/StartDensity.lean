import PolydiscLean.DiscProcess
import PolydiscLean.EqPacking
open MeasureTheory Set
namespace PolydiscLean
noncomputable section

theorem discPoisson_third {w : ℂ} (hw : ‖w‖ ≤ 1/3) (x : Circle1) :
    discPoisson w x ∈ Icc (1/2:ℝ) 2 := by
  have hu := norm_sub_le (boundaryPoint x) w
  have hl := norm_sub_norm_le (boundaryPoint x) w
  rw [norm_boundaryPoint] at hl hu
  have hn : 0 < ‖boundaryPoint x - w‖ := by linarith
  have hp := norm_nonneg w
  rw [discPoisson,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · nlinarith [pow_le_pow_left₀ hn.le hu 2]
  · nlinarith [pow_le_pow_left₀ (show 0 ≤ 1-‖w‖ by linarith) hl 2]

def startDensity (a b : ℂ) (z : Torus2) := discPoisson a z.1 * discPoisson b z.2

theorem startDensity_cont {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    Continuous (startDensity a b) :=
  ((continuous_discPoisson ha).comp continuous_fst).mul ((continuous_discPoisson hb).comp continuous_snd)

theorem startDensity_bound {a b : ℂ} (ha : ‖a‖ ≤ 1/3) (hb : ‖b‖ ≤ 1/3) (z : Torus2) :
    startDensity a b z ∈ Icc (1/4:ℝ) 4 := by
  obtain ⟨ha₁,ha₂⟩ := discPoisson_third ha z.1
  obtain ⟨hb₁,hb₂⟩ := discPoisson_third hb z.2
  unfold startDensity
  exact ⟨by nlinarith,by nlinarith⟩

theorem startDensity_mass {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∫ z, startDensity a b z ∂haar2 = 1 := by
  rw [integral_prod _ (compact_integrable (startDensity_cont ha hb))]
  simp only [startDensity,integral_const_mul,discPoisson_mass hb,mul_one,discPoisson_mass ha]

theorem continuous_torus_mean {g : Torus2 → ℝ} (hg : Continuous g) :
    Continuous (fun x : Circle1 => ∫ y, g (x,y) ∂haar1) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine continuous_of_dominated (F := fun x y => g (x,y)) (μ := haar1) (bound := fun _ => C)
    (fun x => (hg.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hC (x,y) (mem_univ _)) (integrable_const _)
    (Filter.Eventually.of_forall fun y => hg.comp (continuous_id.prodMk continuous_const))

theorem startDensity_change {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    {g : Torus2 → ℝ} (hg : Continuous g) :
    (∫ z, startDensity a b z * g z ∂haar2) =
      ∫ x : Circle1, ∫ y : Circle1, g (discTurn a ha x,discTurn b hb y) ∂haar1 ∂haar1 := by
  let F := fun z : Torus2 => discPoisson b z.2 * g z
  have hc : Continuous F := ((continuous_discPoisson hb).comp continuous_snd).mul hg
  have h := discTurn_real ha (continuous_torus_mean hc)
  have hh (x : Circle1) : (∫ y, g (discTurn a ha x,discTurn b hb y) ∂haar1) =
      ∫ y, F (discTurn a ha x,y) ∂haar1 :=
    discTurn_real hb (g := fun y => g (discTurn a ha x,y))
      (hg.comp (continuous_const.prodMk continuous_id))
  simp_rw [hh]
  refine Eq.trans ?_ h.symm
  have hi : Integrable (fun z => startDensity a b z * g z) (haar1.prod haar1) := compact_integrable ((startDensity_cont ha hb).mul hg)
  rw [integral_prod _ hi]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [F,startDensity,mul_assoc,integral_const_mul])

end
end PolydiscLean

