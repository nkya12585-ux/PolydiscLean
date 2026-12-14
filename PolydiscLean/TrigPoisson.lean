import PolydiscLean.TrigSplit
open MeasureTheory Set Filter AddCircle
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

def productKernel (w : DiscPoint) (x : Torus2) := discPoisson (w 0) x.1 * discPoisson (w 1) x.2

def trigPoisson (f : Torus2 → ℂ) (w : DiscPoint) :=
  ∫ x, (productKernel w x : ℂ) * f x ∂haar2

theorem productKernel_cont {w : DiscPoint} (hw : w ∈ polydisc 2) :
    Continuous (productKernel w) :=
  ((continuous_discPoisson (hw 0)).comp continuous_fst).mul
    ((continuous_discPoisson (hw 1)).comp continuous_snd)

theorem productKernel_eq (w : DiscPoint) (x : Torus 2) :
    schPoisson w x = productKernel w (x 0,x 1) := by
  rw [schPoisson,Fin.prod_univ_two]
  rfl

theorem trigPoisson_add {w : DiscPoint} (hw : w ∈ polydisc 2)
    {f g : Torus2 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    trigPoisson (fun x => f x + g x) w = trigPoisson f w + trigPoisson g w := by
  have hc := Complex.continuous_ofReal.comp (productKernel_cont hw)
  unfold trigPoisson
  simp_rw [mul_add]
  exact integral_add ((hc.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem trigPoisson_sub {w : DiscPoint} (hw : w ∈ polydisc 2)
    {f g : Torus2 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    trigPoisson (fun x => f x - g x) w = trigPoisson f w - trigPoisson g w := by
  have hc := Complex.continuous_ofReal.comp (productKernel_cont hw)
  unfold trigPoisson
  simp_rw [mul_sub]
  exact integral_sub ((hc.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem trigPoisson_star (f : Torus2 → ℂ) (w : DiscPoint) :
    trigPoisson (fun x => conj (f x)) w = conj (trigPoisson f w) := by
  simp only [trigPoisson,← integral_conj,map_mul,Complex.conj_ofReal]

def signedPower (k : ℤ) (z : ℂ) := if 0 ≤ k then z^k.natAbs else conj z ^ k.natAbs

theorem signedPower_fourier (k : ℤ) (x : Circle1) :
    fourier k x = signedPower k (boundaryPoint x) := by
  by_cases h : 0 ≤ k
  · rw [signedPower,if_pos h,← schFourier_nat,Int.natCast_natAbs,abs_of_nonneg h]
  · rw [signedPower,if_neg h,← map_pow,← schFourier_nat,Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge h),fourier_neg,starRingEnd_self_apply]

theorem signedPower_mean (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ x, (discPoisson z x : ℂ) * fourier k x ∂haar1) = signedPower k z := by
  have hh := discPoisson_average (f := fun y => y^k.natAbs) (by fun_prop) hz
  simp only [Complex.real_smul] at hh
  simp_rw [signedPower_fourier,signedPower]
  split_ifs
  · exact hh
  · simpa only [← integral_conj,map_mul,Complex.conj_ofReal,map_pow] using congrArg (conj) hh

theorem trigPoisson_atom (a b : ℤ) (c : ℂ) {w : DiscPoint} (hw : w ∈ polydisc 2) :
    trigPoisson (fun x => c * char2 a b x) w = c * (signedPower a (w 0) * signedPower b (w 1)) := by
  rw [← signedPower_mean a (hw 0),← signedPower_mean b (hw 1),
    ← integral_prod_mul,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [productKernel,char2]; ring)

end
end PolydiscLean
