import PolydiscLean.ConeMeasurable
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def coneProduct (m : ℕ) := (torusMeasure m).prod haar1
def vectorArea (p c : ℝ) (G : ι → (Fin m → ℂ) → ℂ) :=
  ∫⁻ a : Torus m × Circle1, (∑ i, coneEnergyAt c a.1 a.2 (G i)) ^ (p/2) ∂coneProduct m

theorem area_as_product {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) (p c : ℝ) :
    slicedArea p c G =
      ∫⁻ a : Torus m × Circle1, coneEnergyAt c a.1 a.2 G ^ (p/2) ∂coneProduct m :=
  (lintegral_prod _ ((cone_energy_measurable hg c).pow_const _).aemeasurable).symm

theorem cone_memLp {G : (Fin m → ℂ) → ℂ} (hg : DifferentiableOn ℂ G (polydisc m))
    {p c : ℝ} (hp : 0 < p) (hf : slicedArea p c G ≠ ∞) :
    ∀ᵐ a ∂coneProduct m, MemLp (deriv (slice G a.1)) 2 (areaMeasure.restrict (cone c a.2)) := by
  rw [area_as_product hg] at hf
  filter_upwards [ae_lt_top ((cone_energy_measurable hg c).pow_const (p/2)) hf] with a ha
  have e : coneEnergyAt c a.1 a.2 G ≠ ∞ := by
    intro q
    rw [q,ENNReal.top_rpow_of_pos (by positivity)] at ha
    exact lt_irrefl _ ha
  have hm : AEStronglyMeasurable (deriv (slice G a.1)) (areaMeasure.restrict (cone c a.2)) :=
    (measurable_deriv _).aestronglyMeasurable
  have hh : eLpNorm (deriv (slice G a.1)) 2 (areaMeasure.restrict (cone c a.2)) < ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm]
    simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_two,coneEnergyAt,squareEnergy] using
      ENNReal.rpow_lt_top_of_nonneg (show 0 ≤ (1:ℝ)/2 by norm_num) e
  exact hh

theorem vector_area_kh {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) {p c : ℝ}
    (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n) (hf : ∀ i, slicedArea p c (G i) ≠ ∞) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * vectorArea p c G ≤
      khLow p * ∑ s, slicedArea p c (mix G s) ∧
    ∑ s, slicedArea p c (mix G s) ≤
      khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * vectorArea p c G := by
  have h := ae_all_iff.mpr (fun i => cone_memLp (hg i) hp (hf i))
  simp_rw [area_as_product (mix_diff hg _)]
  rw [← lintegral_finsetSum univ (fun s _ => (cone_energy_measurable (mix_diff hg s) c).pow_const _)]
  unfold vectorArea
  constructor
  · rw [← lintegral_const_mul' _ _ (by finiteness),← lintegral_const_mul' _ _ (by unfold khLow; finiteness)]
    exact lintegral_mono_ae (h.mono fun a ha => (cone_energy_kh hg hp n hn c a.1 a.2 ha).1)
  · rw [← lintegral_const_mul' _ _ (by unfold khHigh; finiteness)]
    exact lintegral_mono_ae (h.mono fun a ha => (cone_energy_kh hg hp n hn c a.1 a.2 ha).2)
end
end PolydiscLean
