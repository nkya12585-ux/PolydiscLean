import PolydiscLean.TheoremTail

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PolydiscLean

theorem antitone_tendsto_one_left_of_radii {A : ℝ → ℝ≥0∞} (hA : Antitone A) :
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 (⨅ n, A (radii n).val)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht1 : t < 1 := ht
    let r : Radius := ⟨max t (1 / 2), lt_max_of_lt_right (by norm_num), max_lt ht1 (by norm_num)⟩
    obtain ⟨n, hn⟩ := radii_cofinal r
    have htn : t ≤ (radii n).val := (le_max_left t (1 / 2)).trans hn
    exact ha.trans_le ((iInf_le (fun n => A (radii n).val) n).trans (hA htn))
  · intro a ha
    obtain ⟨n, hn⟩ := iInf_lt_iff.mp ha
    have hnear : ∀ᶠ t in (𝓝[<] (1 : ℝ)), (radii n).val < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (radii n).property.2)
    exact hnear.mono fun t ht => (hA ht.le).trans_lt hn

theorem polynomialCollarPower_tendsto_one_left {d : ℕ}
    (μ : Measure (Fin d → ℂ)) (p : ℝ) :
    Tendsto (polynomialCollarPower μ p) (𝓝[<] (1 : ℝ))
      (𝓝 (⨅ n, polynomialCollarPower μ p (radii n).val)) :=
  antitone_tendsto_one_left_of_radii (polynomialCollarPower_antitone μ p)

theorem collar_testPower_tendsto_one_left {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ)) (p : ℝ) :
    Tendsto (fun t => oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d + 1) t)) p 1)
      (𝓝[<] (1 : ℝ))
      (𝓝 (⨅ n, oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d + 1) (radii n).val)) p 1)) :=
  antitone_tendsto_one_left_of_radii (collar_testPower_antitone μ p)

theorem oneCoordinate_test_tendsto_zero_right {d : ℕ} (μ : Measure (Fin (d + 1) → ℂ))
    {p : ℝ} (hp : 0 ≤ p) (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) :
    Tendsto (oneCoordinateTestPowerConstantTotal μ p) (𝓝[>] (0 : ℝ))
      (𝓝 (⨅ s : Ioi (0 : ℝ), oneCoordinateTestPowerConstantTotal μ p s.val)) := by
  let A := oneCoordinateTestPowerConstantTotal μ p
  have hA : Monotone A := fun _ _ h =>
    iSup_mono fun j => oneCoordinateTestPowerConstant_mono μ hp hμ j h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (iInf_le (fun s : Ioi (0 : ℝ) => A s.val) ⟨t, ht⟩)
  · intro a ha
    obtain ⟨s, hs⟩ := iInf_lt_iff.mp ha
    have hnear : ∀ᶠ t in (𝓝[>] (0 : ℝ)), t < s.val :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < s.val from s.property))
    exact hnear.mono fun t ht => (hA ht.le).trans_lt hs

theorem oneCoordinate_test_right_limit_finite_iff {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {Φ : (Fin m → ℂ) → Fin (d + 1) → ℂ}
    (hd : DifferentiableOn ℂ Φ (polydisc m)) (hΦ : MapsTo Φ (polydisc m) (polydisc (d + 1)))
    {W : Torus m → Fin (d + 1) → ℂ} {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m, Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    let A := oneCoordinateTestPowerConstantTotal ((torusMeasure m).map W) p
    A 1 ≠ ∞ ↔ (⨅ s : Ioi (0 : ℝ), A s.val) ≠ ∞ := by
  intro A
  have h := (oneCoordinate_polynomial_bounded_iff hp hd hΦ hσ ht).2
  refine ⟨fun hA => ne_top_of_le_ne_top hA (iInf_le (fun s : Ioi (0 : ℝ) => A s.val) ⟨1, by exact (zero_lt_one : (0 : ℝ) < 1)⟩), ?_⟩
  intro hInf
  obtain ⟨s, hs⟩ := iInf_lt_iff.mp hInf.lt_top
  exact h.mpr ⟨s.val, s.property, hs.ne⟩

end PolydiscLean
