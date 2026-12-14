import PolydiscLean.SchExtension
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

def schPowerBound (d : ℕ) (q : ℝ) :=
  if q ≤ 1 then schLocalBound d q else schLargeBound d (1/(2*q)) q

theorem schExponent_gap {q : ℝ} (hq : 0 < q) : 0 < 1 + 1/(2*q) - 2*(1/(2*q))*q := by
  rw [show 2*(1/(2*q))*q = 1 by field_simp]
  simpa using (show 0 < 1/(2*q) by positivity)

theorem schPowerBound_finite (d : ℕ) {q : ℝ} (hq : 0 < q) : schPowerBound d q ≠ ∞ := by
  unfold schPowerBound
  split
  · exact schLocalBound_finite d hq
  · next h => exact schLargeBound_finite d (by positivity) (le_of_not_ge h) (schExponent_gap hq)

theorem schExtends.spectral {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d}
    {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (he : schExtends hc T)
    (ho : ∀ᵐ w ∂μ, w ∈ polydisc d) {ι : Type} (b : HilbertBasis ι ℂ (schHardy d)) (q : ℝ) :
    schSpectralPower T b (2*q) = ∑' i, schIntegralPower μ (b i) ^ q := by
  refine tsum_congr fun i => ?_
  rw [← schPower_two_mul,schLp_square,schIntegralPower]
  exact congrArg (· ^ q) (lintegral_congr_ae ((he.rep ho (b i)).mono fun w hw => by simp only [hw]))

theorem schUpper {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d}
    {T : schHardy d →L[ℂ] Lp ℂ 2 μ} (he : schExtends hc T) (ht : IsCompactOperator T)
    {ι : Type} {b : HilbertBasis ι ℂ (schHardy d)} (hb : SchSingularBasis T b)
    {q : ℝ} (hq : 0 < q) :
    schSpectralPower T b (2*q) ≤ schPowerBound d q * schCellSum μ q := by
  unfold schPowerBound
  split
  · next h => exact schSmall_upper he ht hb hq h
  · next h =>
    have ho := schCompact_support he ht
    rw [he.spectral ho]
    exact schLarge_sum ho b (by positivity) (le_of_not_ge h) (schExponent_gap hq)

theorem schSufficient (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {q : ℝ} (hq : 0 < q) (hs : schWindowSum μ q ≠ ∞) :
    ∃ T, schExtends hc T ∧ SchClass T (2*q) := by
  rcases le_total q 1 with h|h
  · exact schSmall_exists hc hq h hs
  obtain ⟨ho,hf⟩ := (sch_sum_iff hq μ hc).mp hs
  let C := schLargeBound d (1/(2*q)) q * schCellSum μ q
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (schLargeBound_finite _ (by positivity) h (schExponent_gap hq)) hf
  have hB {ι : Type} (b : HilbertBasis ι ℂ (schHardy d)) :
      ∑' i, schIntegralPower μ (b i) ^ q ≤ C :=
    schLarge_sum ho b (by positivity) h (schExponent_gap hq)
  obtain ⟨T,he⟩ := schFunction_extend hc ho (B := (C ^ q⁻¹) ^ (1/2:ℝ))
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC))
    (fun _ hx => schFunction_unit ho hx hq (fun _ => hB))
  have hn {ι : Type} (b : HilbertBasis ι ℂ (schHardy d)) : schSpectralPower T b (2*q) ≠ ∞ := by
    rw [he.spectral ho]
    exact ne_top_of_le_ne_top hC (hB b)
  have ht := schCompact_of_all_bases T (show 0 < 2*q by positivity) (fun _ => hn)
  obtain ⟨ι,b,hb⟩ := schSingularBasis_exists T ht
  exact ⟨T,he,ht,ι,b,hb,hn b⟩

end
end PolydiscLean
