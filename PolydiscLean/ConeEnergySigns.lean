import PolydiscLean.L2Signs
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def coneEnergyAt (c : ℝ) (u : Torus m) (t : Circle1) (G : (Fin m → ℂ) → ℂ) :=
  squareEnergy (areaMeasure.restrict (cone c t)) (deriv (slice G u))

theorem cone_energy_kh {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) {p : ℝ} (hp : 0 < p)
    (n : ℕ) (hn : p/2 ≤ n) (c : ℝ) (u : Torus m) (t : Circle1)
    (h : ∀ i, MemLp (deriv (slice (G i) u)) 2 (areaMeasure.restrict (cone c t))) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * (∑ i, coneEnergyAt c u t (G i)) ^ (p/2) ≤
      khLow p * ∑ s, coneEnergyAt c u t (mix G s) ^ (p/2) ∧
    ∑ s, coneEnergyAt c u t (mix G s) ^ (p/2) ≤
      khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * (∑ i, coneEnergyAt c u t (G i)) ^ (p/2) := by
  have e (s : ι → Bool) : squareEnergy (areaMeasure.restrict (cone c t))
      (fun z => walk (fun i => deriv (slice (G i) u) z) s) =
        coneEnergyAt c u t (mix G s) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (cone_measurable c t)] with z hz
    rw [slice_mix_deriv hg u s hz.1]
  unfold coneEnergyAt at e ⊢
  simpa only [e] using l2_kh _ h hp n hn
end
end PolydiscLean
