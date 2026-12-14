import PolydiscLean.MeanMonotone
open MeasureTheory Metric Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
def radii (n : ℕ) : Radius :=
  ⟨1 - 1 / (n+2:ℝ), by
    constructor
    · rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact sub_lt_self _ (by positivity)⟩

theorem radii_mono : Monotone radii := by
  intro n m h
  change 1 - 1 / (n+2:ℝ) ≤ 1 - 1 / (m+2:ℝ)
  gcongr

theorem radii_cofinal (r : Radius) : ∃ n, r ≤ radii n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (1 - r.val))
  have h := (div_lt_iff₀ (sub_pos.mpr r.property.2)).mp hn
  refine ⟨n,?_⟩
  change r.val ≤ 1 - 1 / (n+2:ℝ)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  nlinarith [r.property.2]

def rMean (p : ℝ) (g : ℂ → ℂ) (r : Radius) :=
  ∫⁻ t, ‖g ((r.val:ℂ) * boundaryPoint t)‖ₑ ^ p ∂haar1

theorem rMean_convert (F : Circle1 → ℂ) {p : ℝ} (hp : 0 < p)
    (h : Continuous (fun t => ‖F t‖ ^ p)) :
    (∫⁻ t, ‖F t‖ₑ ^ p ∂haar1) = ENNReal.ofReal (∫ t, ‖F t‖ ^ p ∂haar1) := by
  have hh : Integrable (fun t => ‖F t‖ ^ p) haar1 :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[haar1] (fun t => ‖F t‖ ^ p) := ae_of_all _ fun t => Real.rpow_nonneg (norm_nonneg (F t)) p
  rw [ofReal_integral_eq_lintegral_ofReal hh hn]
  apply lintegral_congr
  intro t
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (F t)) hp.le,ofReal_norm]

theorem rMean_eq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p : ℝ}
    (hp : 0 < p) (r : Radius) : rMean p f r = ENNReal.ofReal (rotMean f p r.val) := by
  have hc : Continuous boundaryPoint := (fourier (T := (1:ℝ)) 1).continuous
  have ha : Continuous (fun t => f ((r.val:ℂ) * boundaryPoint t)) := by
    apply hf.continuousOn.comp_continuous (continuous_const.mul hc)
    intro t
    change ‖(r.val:ℂ) * boundaryPoint t‖ < 1
    rw [norm_mul,show ‖boundaryPoint t‖ = 1 from Circle.norm_coe _,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
    exact r.property.2
  have h := ha.norm.rpow_const (p := p) (fun _ => Or.inr hp.le)
  exact rMean_convert (fun t => f ((r.val:ℂ) * boundaryPoint t)) hp h

theorem rMean_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p : ℝ}
    (hp : 0 < p) : Monotone (rMean p f) := by
  intro r R h
  rw [rMean_eq hf hp,rMean_eq hf hp]
  exact ENNReal.ofReal_le_ofReal (rot_mono hf hp h)

theorem hardy_seq {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisc) {p : ℝ} (hp : 0 < p) :
    hardyPower p f = ⨆ n, rMean p f (radii n) := by
  change (⨆ r, rMean p f r) = _
  apply le_antisymm
  · apply iSup_le
    intro r
    obtain ⟨n,h⟩ := radii_cofinal r
    exact (rMean_mono hf hp h).trans (le_iSup (fun n => rMean p f (radii n)) n)
  · exact iSup_le fun n => le_iSup (rMean p f) (radii n)
end
end PolydiscLean
