import PolydiscLean.ReflectUnbounded
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem reflected_dyadic_bound (μ : Measure DiscPoint) :
    (⨆ R, dyadicRatio (μ.map reflectFirst) R) ≤ rectanglePower μ 1 := by
  refine iSup_le fun R => ?_
  unfold dyadicRatio dyadicArea
  rw [ENNReal.ofReal_mul (scaleWidth_pos _).le]
  have hsub : dyadicBox R ⊆ bidiscBox 0 (dyadicCenter R.1) (scaleWidth R.1.1)
      (dyadicCenter R.2) (scaleWidth R.2.1) :=
    fun _ hw => ⟨dyadicDisc_subset _ hw.1, dyadicDisc_subset _ hw.2⟩
  refine (ENNReal.div_le_div_right (measure_mono hsub) _).trans ?_
  rw [Measure.map_apply reflectFirst_cont.measurable (bidiscBox_measurable _ _ _ _ _),
    reflectFirst_box]
  exact le_iSup_of_le (0 : Fin 2) (le_iSup_of_le (-dyadicCenter R.1)
    (le_iSup_of_le (scaleWidth R.1.1) (le_iSup_of_le (dyadicCenter R.2)
      (le_iSup_of_le (scaleWidth R.2.1)
        (le_iSup_of_le ⟨scaleWidth_pos _,scaleWidth_le_one _,scaleWidth_le_one _⟩
          (le_iSup_of_le ⟨scaleWidth_pos _,scaleWidth_le_one _⟩ le_rfl))))))

def BoundaryRealizable (ν : Measure DiscPoint) :=
  ∃ (m : ℕ) (Ψ : (Fin m → ℂ) → DiscPoint) (V : Torus m → DiscPoint) (σ : ℕ → ℕ),
    DifferentiableOn ℂ Ψ (polydisc m) ∧ MapsTo Ψ (polydisc m) (polydisc 2) ∧
    Tendsto σ atTop atTop ∧ (∀ᵐ x ∂torusMeasure m,
      Tendsto (fun n => Ψ (ray x (radii (σ n)).val)) atTop (𝓝 (V x))) ∧
    (torusMeasure m).map V = ν

theorem BoundaryRealizable.polyBound {ν : Measure DiscPoint} (h : BoundaryRealizable ν)
    (hf : (⨆ R, dyadicRatio ν R) ≠ ∞) : PolyBound ν 2 := by
  obtain ⟨m,Ψ,V,σ,hd,hm,hσ,ht,rfl⟩ := h
  obtain ⟨_,_,_,_,hh⟩ := dyadic_operator_bounds (le_refl (2:ℝ))
  obtain ⟨C,hC,hb⟩ := (hh hd hm hσ ht).2.2.1.mpr hf
  obtain ⟨_,_,he⟩ := pushforward_for_holomorphic_tests hd hm hσ ht
  refine ⟨C,hC,fun Q => ?_⟩
  rw [← he 2 (by norm_num) _ (mvPoly_eval_continuous Q) (differentiable_mvPolynomial_eval Q).differentiableOn]
  exact hb _ ((analyticOnNhd_mvPolynomial_eval Q).mono (subset_univ _))

theorem cor_reflect {Φ W} (H : OpenExample Φ W) :
    let μ := (torusMeasure 2).map W
    let ν := μ.map reflectFirst
    rectangleAreaPower ν = rectangleAreaPower μ ∧
    Tendsto (rectangleAreaPower ν) (𝓝[>] 0) (𝓝 0) ∧
    (∀ p : ℝ, 0 < p → ¬ PolyBound ν p) ∧ ¬ BoundaryRealizable ν := by
  intro μ ν
  refine ⟨reflectFirst_area μ,by rw [show ν = μ.map reflectFirst from rfl,reflectFirst_area]; exact H.rect,
    fun _ hp => H.reflect_unbounded hp,?_⟩
  intro hr
  obtain ⟨σ,hσ,ht⟩ := H.limit
  obtain ⟨_,_,_,_,hh⟩ := dyadic_operator_bounds (le_refl (2:ℝ))
  have he : (⨆ R, dyadicRatio μ R) ≠ ∞ :=
    (hh H.diff H.maps hσ ht).2.2.1.mp (H.bounds le_rfl)
  exact H.reflect_unbounded (by norm_num : (0:ℝ)<2) (hr.polyBound
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) he)
      ((reflected_dyadic_bound μ).trans (dyadic_bounded_comparison μ).2)))

end
end PolydiscLean
