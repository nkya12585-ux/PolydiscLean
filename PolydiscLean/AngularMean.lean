import PolydiscLean.TransportAverage
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section
namespace PhaseProfile
variable (P : PhaseProfile)

theorem angularLaw_prob (H : PhaseData) {B : ℕ} (hb : 1 ≤ B) (K i k : ℕ) :
    (∫ z, P.angularLaw H B K i k z ∂haar2) = 1 ∧
    ∀ z, 0 ≤ P.angularLaw H B K i k z := by
  induction k with
  | zero => simp [angularLaw]
  | succ k ih =>
    have h := H.transport_mass P (path_pos hb K i k) (path_pos hb K (2^K-1-i) k)
      (P.angularLaw_cont H hb K i k)
    exact ⟨h.trans ih.1,fun z => integral_nonneg fun _ => mul_nonneg (ih.2 _) (P.bounds _).1⟩

def terminalMean (H : PhaseData) (B K : ℕ) (t : ℝ) (g : (Fin 2 → ℂ) → ℝ) :=
  (2 : ℝ)⁻¹ ^ K * ∑ i ∈ range (2^K),
    ∫ z, P.angularLaw H B K i K z * g (treeTorus B K t i z) ∂haar2

theorem terminalMean_one (H : PhaseData) {B : ℕ} (hb : 1 ≤ B) (K : ℕ) (t : ℝ) :
    P.terminalMean H B K t (fun _ => 1) = 1 := by
  unfold terminalMean
  simp_rw [mul_one,fun i => (P.angularLaw_prob H hb K i K).1]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  rw [← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow]

theorem terminalMean_comparison (H : PhaseData) {B : ℕ} (hb : 1 ≤ B) (K : ℕ) (t : ℝ)
    (hc : ∀ i z, |P.angularLaw H B K i K z - ‖weight B K i P.c z‖| ≤ 1/100)
    (g : (Fin 2 → ℂ) → ℝ) (hg : Continuous g) (hn : ∀ w, 0 ≤ g w)
    {A : ℝ} (ha : ∀ i, (∫ z, g (treeTorus B K t i z) ∂haar2) ≤ A) :
    |P.terminalMean H B K t g - ((2:ℝ)⁻¹ ^ K * ∑ i ∈ range (2^K),
        ∫ z, ‖weight B K i P.c z‖ * g (treeTorus B K t i z) ∂haar2)| ≤ 1/100*A := by
  unfold terminalMean
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)⁻¹ ^ K)]
  have h (i : ℕ) := hg.comp (treeTorus_continuous B K t i)
  refine le_trans (b := (2:ℝ)⁻¹^K * ∑ _ ∈ range (2^K), (1/100:ℝ)*A)
    (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (by positivity)) ?_
  · intro i _
    have hw : Continuous (weight B K i P.c) := cont_variable B K i (fun _ => P.c)
    let F := fun z => P.angularLaw H B K i K z * g (treeTorus B K t i z)
    let G := fun z => ‖weight B K i P.c z‖ * g (treeTorus B K t i z)
    have hi : Integrable F haar2 := compact_integrable ((P.angularLaw_cont H hb K i K).mul (h i))
    have hj : Integrable G haar2 := compact_integrable (hw.norm.mul (h i))
    change |(∫ z, F z ∂haar2) - (∫ z, G z ∂haar2)| ≤ _
    rw [← integral_sub hi hj,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hh : Integrable (fun z => g (treeTorus B K t i z)) haar2 := compact_integrable (h i)
    refine le_trans (b := ∫ z, (1/100:ℝ)*g (treeTorus B K t i z) ∂haar2)
      (integral_mono (hi.sub hj).norm (hh.const_mul _) ?_) ?_
    · intro z
      simp only [F,G,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hn _)]
      exact mul_le_mul_of_nonneg_right (hc i z) (hn _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (ha i) (by norm_num)
  · rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow,one_mul]

end PhaseProfile
end
end PolydiscLean
