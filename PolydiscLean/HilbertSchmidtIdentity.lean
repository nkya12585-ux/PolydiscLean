import PolydiscLean.TheoremSchComp
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem hilbert_schmidt_identity {m d : ℕ} {Φ : (Fin m → ℂ) → Fin d → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hm : MapsTo Φ (polydisc m) (polydisc d))
    {W : Torus m → Fin d → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    schCompHilbertSum Φ = (∫⁻ w, ∏ j, (1 - ‖w j‖ₑ ^ 2)⁻¹ ∂(torusMeasure m).map W) ∧
    ∀ U, SchCompExtends W U → ∀ {ι : Type} (b : HilbertBasis ι ℂ (schHardy d)),
      schSpectralPower U b 2 = schCompHilbertSum Φ := by
  refine ⟨(schCompHilbert hd hm hσ ht).1.trans (schHilbertSum_eq _),?_⟩
  intro U hu ι b
  let J := (schHardyBoundary m).subtypeₗᵢ
  rw [← (schIsometry J U b 2).2,schHS_spectral]
  exact (schComp_two hd hm hσ ht).2 _ hu

theorem identity_not_schatten (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ¬ ∃ U, SchCompExtends (fun u : Torus (d+1) => ray u 1) U ∧ SchClass U r := by
  rintro ⟨U,hu,hc⟩
  let F := id (α := Fin (d+1) → ℂ)
  let W := fun u : Torus (d+1) => ray u 1
  have hd : DifferentiableOn ℂ F (polydisc (d+1)) := differentiableOn_id
  have hm : MapsTo F (polydisc (d+1)) (polydisc (d+1)) := fun _ h => h
  have ht : ∀ᵐ u ∂torusMeasure (d+1),
      Tendsto (fun n => F (ray u (radii (id n)).val)) atTop (𝓝 (W u)) :=
    ae_of_all _ (trace_of_closed_extension (Φ := F) continuousOn_id)
  obtain ⟨_,_,_,_,hs⟩ := theorem_sch_comp (d+1) hr
  obtain ⟨ι,b,hb,_⟩ := hc.2
  have ho := ((hs hd hm (σ := id) ht).2 hu hc hb).1
  obtain ⟨hw,_,_⟩ := trace_distribution hd.continuousOn (fun _ hz j => (hm hz j).le) (σ := id) ht
  obtain ⟨u,h⟩ := ((ae_map_iff hw (isOpen_polydisc _).measurableSet).mp ho).exists
  have hx : ‖(1:ℂ) * boundaryPoint (u 0)‖ < 1 := h 0
  rw [one_mul,show ‖boundaryPoint (u 0)‖ = 1 from Circle.norm_coe _] at hx
  exact lt_irrefl _ hx

end
end PolydiscLean
