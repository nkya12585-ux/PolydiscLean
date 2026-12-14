import PolydiscLean.TheoremTail
import PolydiscLean.CompactMeshEstimates
import PolydiscLean.TheoremAllSufficiency

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace PolydiscLean

theorem collar_peak_split {d : ℕ} {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hr1 : r ≤ 1) (L : ℕ) (hL : 1 < L*r) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (μ : Measure (Fin (d + 1) → ℂ)),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc (d + 1)) → ∀ b : ℝ,
      let A := oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCollar (d+1) b)) p 1
      A ≠ ∞ → ∀ (j : Fin (d+1)) (N : ℕ) (a t : Fin N → ℝ)
      (P : Fin N → MvPolynomial (Fin d) ℂ), (∀ i, 0 < t i ∧ t i ≤ 1) →
      let X := fun w i => polynomialWindowPeak j (a i) (t i) L (P i) w
      vectorPower μ p X ≤ C * A * arcFamilyPower ((torusMeasure d).map boundaryValues) p
        (fun i => circleArc (a i) (t i)) (fun i w => MvPolynomial.eval w (P i)) +
        vectorPower (μ.restrict (polydiscCore (d+1) b)) p X := by
  obtain ⟨K,hK,h⟩ := polynomialWindowPeak_pout_uniform (d := d) hr hrp hr1 L
  have hp := hr.trans hrp
  let q := ENNReal.ofReal ((2:ℝ)^(-((L:ℝ)*r-1)))
  have hq : q < 1 := by
    unfold q
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let B := ∑' k : ℕ, q ^ k
  have hB : B ≠ ∞ := by
    unfold B
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq).ne'
  have he : 0 ≤ p/r := by positivity
  refine ⟨K^(p/r) * B^(p/r), ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg he hK)
    (ENNReal.rpow_ne_top_of_nonneg he hB), ?_⟩
  intro μ hμ b A hA j N a t P ht X
  let ν := μ.restrict (polydiscCollar (d+1) b)
  have hj : oneCoordinateTestPowerConstant ν p 1 j ≤ A :=
    le_iSup (oneCoordinateTestPowerConstant ν p 1) j
  have hb := discWindowTestBound_of_lt_top ν j (ne_top_of_le_ne_top hA hj)
  have hs := h ν (ae_restrict_of_ae hμ) j hb 1 N a t P
    (fun i => ⟨(ht i).1,(ht i).2,(ht i).2⟩)
  have hm (k : ℕ) : min ((2:ℝ)^k*1) 1 = 1 := by
    rw [mul_one, min_eq_right (one_le_pow₀ one_le_two)]
  simp_rw [hm] at hs
  rw [ENNReal.tsum_mul_right] at hs
  have hu := ENNReal.rpow_le_rpow hs he
  simp only [ENNReal.mul_rpow_of_nonneg _ _ he, ← ENNReal.rpow_mul,
    show r/p * (p/r) = 1 by field_simp, ENNReal.rpow_one] at hu
  have split : vectorPower μ p X = vectorPower ν p X +
      vectorPower (μ.restrict (polydiscCore (d+1) b)) p X := by
    unfold vectorPower ν
    rw [← lintegral_add_measure, restrict_polydiscCollar_add_core]
  rw [split]
  refine add_le_add (hu.trans ?_) le_rfl
  unfold B q
  rw [show ∀ x y z w : ℝ≥0∞, x * y * (z * w) = x * z * w * y from
    fun _ _ _ _ => by ac_rfl]
  exact mul_le_mul' (mul_le_mul' le_rfl hj) le_rfl

theorem core_peak_tail_zero {d : ℕ} (μ : Measure (Fin (d+1) → ℂ))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+1)) {p : ℝ} (hp : 0 < p)
    (hf : oneCoordinateTestPowerConstantTotal μ p 1 ≠ ∞)
    {b : ℝ} (hb : b < 1) {q : ℝ≥0∞} (hq : q < 1) {β : ℝ} (hβ : 0 < β) :
    let A := oneCoordinateTestPowerConstantTotal (μ.restrict (polydiscCore (d+1) b)) p
    Tendsto (fun n => ∑' k : ℕ, q ^ k * A (min ((2:ℝ)^k * scaleWidth n) 1) ^ β)
      atTop (𝓝 0) := by
  intro A
  have h0 : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < 1-b :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hb))
    exact he.mono fun s hs => (core_oneCoordinateTestPowerConstantTotal_eq_zero μ hp hs).symm
  have hm : Monotone A := fun _ _ h => iSup_mono fun j =>
    oneCoordinateTestPowerConstant_mono _ hp.le (ae_restrict_of_ae hμ) j h
  exact windowTail_ennreal_tendsto_zero hq h0 hm (ne_top_of_le_ne_top hf
    (oneCoordinateTestPowerConstantTotal_mono_measure Measure.restrict_le_self p 1)) hβ

end PolydiscLean