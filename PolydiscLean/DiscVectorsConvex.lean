import PolydiscLean.DiscMixClosure
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem discVectors_convex {ι : Type} [Fintype ι] {F : ι → DiscPoint → ℝ}
    (hf : ∀ i, Continuous (F i)) (R : ℝ) (a : DiscPoint) :
    Convex ℝ (closure (discVectors R a F)) := by
  intro x hx y hy t s ht hs he
  rw [show s = 1-t by linarith]
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht,by linarith⟩
  rw [← closure_closure (s := discVectors R a F)]
  refine map_mem_closure₂ (f := fun u v : ι → ℝ => t • u + (1-t) • v)
    (by unfold Function.uncurry; fun_prop) hx hy ?_
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact isClosed_closure.mem_of_tendsto
    (show Tendsto (fun n i => discDoubleMean (F i) (discMix p q t n)) atTop
      (𝓝 (t • (fun i => discMean (F i) p) + (1-t) • (fun i => discMean (F i) q))) from
      tendsto_pi_nhds.mpr
      fun i => discMix_limit hp hq ht' (hf i))
    (Eventually.of_forall fun n => discMix_closure hf hp hq t n)

theorem discLinear_integral {ι X : Type} [Fintype ι] [MeasurableSpace X] {μ : Measure X}
    (L : (ι → ℝ) →L[ℝ] ℝ) {v : X → ι → ℝ} (hv : Integrable v μ) :
    (∫ x, L (v x) ∂μ) = L (fun i => ∫ x, v x i ∂μ) := by
  rw [L.integral_comp_comm hv]
  congr 1
  funext i
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).integral_comp_comm hv).symm

end
end PolydiscLean

