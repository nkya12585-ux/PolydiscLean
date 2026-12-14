import PolydiscLean.PairPatch
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def pairAverage (F : Torus2 × Circle1 → ℝ) (x : Torus2) :=
  ∫ y, F (x,y) ∂haar1

theorem pairAverage_cont {F : Torus2 × Circle1 → ℝ} (hf : Continuous F) :
    Continuous (pairAverage F) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine continuous_of_dominated (F := fun x y => F (x,y)) (μ := haar1) (bound := fun _ => C)
    (fun x => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Eventually.of_forall fun y => hC (x,y) (mem_univ _)) (integrable_const _)
    (Eventually.of_forall fun y => hf.comp (continuous_id.prodMk continuous_const))

theorem pairStrip_average {F : Torus2 × Circle1 → ℝ} (hf : Continuous F)
    {J : Set Torus2} (hj : MeasurableSet J)
    (h : ∀ x ∉ J, ∀ y, F (x,y) = F (x,0)) :
    Tendsto (fun n => ∫ x in J, F (x,fastPair.wave n x) ∂haar2) atTop
      (𝓝 (∫ x in J, pairAverage F x ∂haar2)) := by
  let b := ∫ x in Jᶜ, pairAverage F x ∂haar2
  have hi : Integrable (pairAverage F) haar2 := compact_integrable (pairAverage_cont hf)
  have he (n) : (∫ x in J, F (x,fastPair.wave n x) ∂haar2) =
      (∫ x, F (x,fastPair.wave n x) ∂haar2) - b := by
    have hc : Integrable (fun x => F (x,fastPair.wave n x)) haar2 :=
      compact_integrable (hf.comp (continuous_id.prodMk (fastPair.wave_cont n)))
    rw [eq_sub_iff_add_eq,← integral_add_compl hj hc]
    congr 1
    refine setIntegral_congr_fun hj.compl fun x hx => ?_
    simp [pairAverage,h x hx]
  simp_rw [he]
  have ht := (fastPair.average haar2 hf).sub (tendsto_const_nhds (x := b))
  have he' : (∫ x, pairAverage F x ∂haar2) - b = ∫ x in J, pairAverage F x ∂haar2 :=
    sub_eq_iff_eq_add.mpr (integral_add_compl hj hi).symm
  rw [← he']
  exact ht

end
end PolydiscLean
