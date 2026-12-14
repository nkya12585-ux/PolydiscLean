import PolydiscLean.SchIsometry
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d m : ℕ} {W : Torus m → Fin d → ℂ}

def SchBoundaryExtension (W : Torus m → Fin d → ℂ)
    (U : schHardy d →L[ℂ] Lp ℂ 2 (torusMeasure m)) :=
  ∀ a, ⇑(U (schBasis a)) =ᵐ[torusMeasure m] (schMonomial a ∘ W)

theorem schPullback_isometry (hw : AEMeasurable W (torusMeasure m))
    [IsFiniteMeasure ((torusMeasure m).map W)]
    (hs : ∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) :
    ∃ I : Lp ℂ 2 ((torusMeasure m).map W) →ₗᵢ[ℂ] Lp ℂ 2 (torusMeasure m),
      ∀ a, ⇑(I (schColumn hs a)) =ᵐ[torusMeasure m] (schMonomial a ∘ W) := by
  have hp : MeasurePreserving (hw.mk W) (torusMeasure m) ((torusMeasure m).map W) :=
    ⟨hw.measurable_mk,Measure.map_congr hw.ae_eq_mk.symm⟩
  refine ⟨Lp.compMeasurePreservingₗᵢ ℂ _ hp,fun a => ?_⟩
  refine (Lp.coeFn_compMeasurePreserving (schColumn hs a) hp).trans ?_
  have he : ⇑(schColumn hs a) =ᵐ[(torusMeasure m).map W] schMonomial a :=
    (schMonomial_mem hs a).coeFn_toLp
  filter_upwards [ae_of_ae_map hw he,hw.ae_eq_mk] with u hu hu'
  simpa only [Function.comp_apply,← hu'] using hu

theorem schPullback_iff (hw : AEMeasurable W (torusMeasure m))
    [IsFiniteMeasure ((torusMeasure m).map W)]
    (hs : ∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) (r : ℝ) :
    (∃ U, SchBoundaryExtension W U ∧ SchClass U r) ↔
    (∃ T, schExtends hs T ∧ SchClass T r) := by
  obtain ⟨I,hi⟩ := schPullback_isometry hw hs
  refine Iff.trans ?_ (schExtension_isometry I (schColumn hs) r)
  refine exists_congr fun U => and_congr ?_ Iff.rfl
  constructor
  · exact fun h a => Lp.ext ((h a).trans (hi a).symm)
  · intro h a
    rw [h a]
    exact hi a

theorem schComp_two {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    ((∃ U, SchBoundaryExtension W U ∧ SchClass U 2) ↔
      schWindowSum ((torusMeasure m).map W) 1 ≠ ∞) ∧
    (∀ U, SchBoundaryExtension W U → schHS U = schCompHilbertSum Φ) := by
  obtain ⟨hw,hp,hs⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hΦ hz j).le) ht
  refine ⟨(schPullback_iff hw hs 2).trans (sch_two hs),?_⟩
  intro U hu
  rw [(schCompHilbert hd hΦ hσ ht).1]
  obtain ⟨I,hi⟩ := schPullback_isometry hw hs
  refine tsum_congr fun a => ?_
  have he : U (schBasis a) = I (schColumn hs a) := Lp.ext ((hu a).trans (hi a).symm)
  rw [he,← ofReal_norm,I.norm_map,ofReal_norm,schColumn_sq]

end
end PolydiscLean
