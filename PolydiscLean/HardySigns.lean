import PolydiscLean.Randomization
import PolydiscLean.PolydiscArea
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
def mix (G : ι → (Fin m → ℂ) → ℂ) (s : ι → Bool) (z : Fin m → ℂ) :=
  walk (fun i => G i z) s
def atRadius (G : ι → (Fin m → ℂ) → ℂ) (r : Radius) (u : Torus m) (i : ι) :=
  G i (ray u r.val)
def vectorHardy (p : ℝ) (G : ι → (Fin m → ℂ) → ℂ) :=
  ⨆ r : Radius, vectorPower (torusMeasure m) p (atRadius G r)

theorem mix_diff {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) (s : ι → Bool) :
    DifferentiableOn ℂ (mix G s) (polydisc m) := by
  unfold mix walk signed
  apply DifferentiableOn.fun_sum
  intro i _
  by_cases h : s i = true
  · simpa only [h,ite_true] using hg i
  · simp only [h,ite_false]
    exact (hg i).neg

theorem mix_meas (p : ℝ) (r : Radius) {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) (s : ι → Bool) :
    AEMeasurable (fun t => ‖walk (atRadius G r t) s‖ₑ ^ p) (torusMeasure m) := by
  have h : Continuous (fun u : Torus m => ray u r.val) := by
    apply continuous_pi
    intro j
    exact continuous_const.mul ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
  have hG : Continuous (fun u : Torus m => mix G s (ray u r.val)) := by
    apply (mix_diff hg s).continuousOn.comp_continuous h
    intro u
    apply ray_maps
    change ‖(r.val:ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
    exact r.property.2
  exact (hG.measurable.eNorm.pow_const p).aemeasurable

theorem mix_mono {p : ℝ} (hp : 0 < p) {G : ι → (Fin m → ℂ) → ℂ}
    (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) (s : ι → Bool) :
    Monotone (fun r => signPower (torusMeasure m) p (atRadius G r) s) := by
  intro r R h
  let f := mix G s
  change (∫⁻ u, ‖f (ray u r.val)‖ₑ ^ p ∂torusMeasure m) ≤ ∫⁻ u, ‖f (ray u R.val)‖ₑ ^ p ∂torusMeasure m
  rw [← rotation_mean p r (mix_diff hg s),← rotation_mean p R (mix_diff hg s)]
  exact lintegral_mono (fun u => rMean_mono (slice_diff (mix_diff hg s) u) hp h)

theorem hardy_kh {p : ℝ} (hp : 0 < p) (n : ℕ) (hn : p/2 ≤ n)
    {G : ι → (Fin m → ℂ) → ℂ} (hg : ∀ i, DifferentiableOn ℂ (G i) (polydisc m)) :
    (Fintype.card (ι → Bool):ℝ≥0∞) * vectorHardy p G ≤
      khLow p * ∑ s, polyHardy p (mix G s) ∧
    ∑ s, polyHardy p (mix G s) ≤ khHigh n * (Fintype.card (ι → Bool):ℝ≥0∞) * vectorHardy p G := by
  have e : ∑ s, polyHardy p (mix G s) =
      ⨆ r : Radius, ∑ s, signPower (torusMeasure m) p (atRadius G r) s :=
    ENNReal.finsetSum_iSup_of_monotone (mix_mono hp hg)
  rw [e]
  unfold vectorHardy
  rw [ENNReal.mul_iSup,ENNReal.mul_iSup,ENNReal.mul_iSup]
  exact ⟨iSup_mono (fun r => (kh_integral _ p hp n hn _ (mix_meas p r hg)).1),
    iSup_mono (fun r => (kh_integral _ p hp n hn _ (mix_meas p r hg)).2)⟩
end
end PolydiscLean
