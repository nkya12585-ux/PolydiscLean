import PolydiscLean.BoundaryTraceUniqueness
import PolydiscLean.QuantitativeTheoremAll

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

variable {m d : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}

def IsBoundaryLaw (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ)
    (μ : Measure (Fin (d + 1) → ℂ)) : Prop :=
  ∃ (σ : ℕ → ℕ) (W : Torus m → Fin (d + 1) → ℂ), Tendsto σ atTop atTop ∧
    (∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) ∧
    μ = (torusMeasure m).map W

theorem boundaryLaw_unique (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1))) : ∃! μ, IsBoundaryLaw Φ μ := by
  obtain ⟨σ,W,hs,ht⟩ := polydisc_radial_ae_subsequence hd hΦ
  refine ⟨_, ⟨σ,W,hs.tendsto_atTop,ht,rfl⟩, ?_⟩
  rintro _ ⟨τ,V,hτ,hV,rfl⟩
  exact cofinal_boundary_measure_unique hd hΦ hτ hs.tendsto_atTop hV ht

theorem boundaryLaw_radial (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {μ} (h : IsBoundaryLaw Φ μ) {V : Torus m → Fin (d + 1) → ℂ}
    (hv : ∀ᵐ u ∂torusMeasure m, Tendsto (fun r : ℝ => Φ (ray u r)) (𝓝[<] 1) (𝓝 (V u))) :
    μ = (torusMeasure m).map V := by
  obtain ⟨σ,W,hs,ht,rfl⟩ := h
  exact Measure.map_congr (cofinal_boundary_trace_agrees_with_radial hd hΦ hs ht hv)

def BoundaryTestConclusion (p : ℝ) (K L : ℝ≥0∞)
    (Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ) (μ : Measure (Fin (d + 1) → ℂ)) : Prop :=
  let A := oneCoordinateTestPowerConstantTotal μ p
  let a := ⨅ s : Ioi (0 : ℝ), A s.val
  Tendsto A (𝓝[>] 0) (𝓝 a) ∧
  ((analyticCompBounds p Φ).Nonempty ↔ A 1 ≠ ∞) ∧
  (analyticCompPower p Φ ≠ ∞ ↔ A 1 ≠ ∞) ∧ (A 1 ≠ ∞ ↔ a ≠ ∞) ∧
  (AnalyticHardyCompact m (d + 1) p Φ ↔ a = 0) ∧
  analyticCompPower p Φ ^ (1/p) ≤ K * A 1 ^ (1/p) ∧
  A 1 ^ (1/p) ≤ L * analyticCompPower p Φ ^ (1/p)

theorem oneCoordinate_boundary_law {d : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧
    ∀ {m : ℕ} {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ},
    DifferentiableOn ℂ Φ (polydisc m) → MapsTo Φ (polydisc m) (polydisc (d + 1)) →
    ∃! μ, IsBoundaryLaw Φ μ ∧ BoundaryTestConclusion p K L Φ μ ∧
      ∀ V : Torus m → Fin (d + 1) → ℂ, μ = (torusMeasure m).map V →
        BoundaryTestConclusion p K L Φ ((torusMeasure m).map V) := by
  obtain ⟨K,L,hK,hL,h⟩ := analyticCompPower_criterion (d := d) hp
  refine ⟨K,L,hK,hL,?_⟩
  intro m Φ hd hΦ
  obtain ⟨σ,W,hs,ht,hc⟩ := h hd hΦ
  have hw : IsBoundaryLaw Φ ((torusMeasure m).map W) := ⟨σ,W,hs.tendsto_atTop,ht,rfl⟩
  refine ⟨_, ⟨hw,hc,fun V he => ?_⟩, fun μ hμ => (boundaryLaw_unique hd hΦ).unique hμ.1 hw⟩
  rw [← he]
  exact hc

theorem discWindow_endpoint_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {u : X → ℂ} {η : X → Y}
    {P : (Y → ℂ) → Prop} {p s : ℝ} {M : ℝ≥0∞} (hp : 0 < p)
    (h : DiscWindowTestBound μ ν u η P p s M)
    {N : ℕ} (a t : Fin N → ℝ) (v : Fin N → Y → ℂ)
    (ht : ∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) (hv : ∀ i, P (v i))
    (S : Fin N → Set Circle1)
    (hi : ∀ i, circleArc (a i) (t i) ⊆ S i)
    (hc : ∀ i, S i ⊆ expandedArc (a i) (t i) 1) :
    testPower p μ (fun i => u ⁻¹' ((fun z : Circle1 × ℝ => (z.2 : ℂ) * boundaryPoint z.1) ''
      (S i ×ˢ Icc (1 - t i) 1))) (fun i x => v i (η x)) ≤ M * arcFamilyPower ν p S v := by
  have he : ∀ᵐ x ∂haar1, ∀ i, x ∈ expandedArc (a i) (t i) 1 ↔ x ∈ S i := by
    refine ae_all_iff.mpr fun i => ?_
    have hn (b : ℝ) : ∀ᵐ x ∂haar1, x ≠ (b : Circle1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hn (a i - t i/2), hn (a i + t i/2)] with x hl hr
    refine ⟨fun hx => hi i ?_, fun hxi => hc i hxi⟩
    simp only [expandedArc, one_mul, min_eq_left (ht i).2.2] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y, ⟨hy.1.lt_of_ne (fun e => hl (by rw [e])),
      hy.2.lt_of_ne (fun e => hr (by rw [e]))⟩, rfl⟩
  have eq : arcFamilyPower ν p S v = arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v := by
    refine lintegral_congr fun y => lintegral_congr_ae ?_
    filter_upwards [he] with x hx
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi' : x ∈ S i
    · rw [indicator_of_mem hi', indicator_of_mem ((hx i).mpr hi')]
    · rw [indicator_of_notMem hi', indicator_of_notMem (mt (hx i).mp hi')]
  rw [eq]
  apply le_trans _ (h N a t v ht hv)
  refine lintegral_mono fun x => ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  exact Set.indicator_le_indicator_of_subset (Set.preimage_mono
    (Set.image_mono (Set.prod_mono (hc i) (Set.Subset.refl _)))) (fun _ => zero_le) x

end
end PolydiscLean