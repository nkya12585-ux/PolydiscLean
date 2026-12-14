import PolydiscLean.PhaseDigits
open MeasureTheory Finset Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

structure PhaseProfile where
  D : ℕ
  c : Digit D → ℂ
  F : Circle1 → ℝ
  cont : Continuous F
  bounds : ∀ u, F u ∈ Set.Icc (0:ℝ) 2
  mean : (∫ u, F u ∂haar1) = 1
  expansion : ∀ u, (F u : ℂ) = ∑ m : Digit D, c m * fourier m.val u

namespace PhaseProfile

def moment (P : PhaseProfile) := ∫ u, (P.F u)^2 / 2 ∂haar1

theorem dc (P : PhaseProfile) : P.c (zeroDigit P.D) = 1 := by
  have h : (∫ u, (P.F u : ℂ) ∂haar1) = 1 := by
    rw [integral_complex_ofReal,P.mean,Complex.ofReal_one]
  simp_rw [P.expansion] at h
  rw [integral_finsetSum _ (fun i _ =>
    (continuous_const.mul (fourier i.val).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),sum_eq_single (zeroDigit P.D)] at h
  · simpa [zeroDigit,fourier_zero] using h
  · intro i _ hi
    rw [integral_const_mul,haar_zero (show i.val ≠ 0 from fun e => hi (Subtype.ext e)),mul_zero]
  · simp

theorem eval (P : PhaseProfile) (x y : ℤ) (z : Torus2) :
    (∑ m : Digit P.D, P.c m * char2 (m.val * x) (-(m.val * y)) z) =
      (P.F (treePhase x y z) : ℂ) := by
  rw [P.expansion]
  simp_rw [fourier_treePhase]

theorem bound (P : PhaseProfile) (x y : ℤ) (z : Torus2) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit P.D, P.c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ) :=
  ⟨_,(P.bounds _).1,(P.bounds _).2,P.eval x y z⟩

theorem exists_large (K : ℕ) : ∃ P : PhaseProfile, (99:ℝ)/100 < P.moment ^ K := by
  let E := fun n => ∫ x, 1 - phaseWave n x ^ 2 ∂haar1
  have hl : Tendsto (fun n => (1 - E n / 2)^K) atTop (𝓝 1) := by
    have h : Tendsto E atTop (𝓝 0) := phaseWave_mean_limit
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (h.div_const 2)).pow K
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hl).1 ((99:ℝ)/100) (by norm_num)).exists
  obtain ⟨D,c,hc⟩ := phaseWave_digits n
  have hi := (phaseWave_cont n).integrable_of_hasCompactSupport
    (μ := haar1) (HasCompactSupport.of_compactSpace _)
  have hm : (∫ u, 1 + phaseWave n u ∂haar1) = 1 := by
    rw [integral_add (integrable_const _) hi,phaseWave_mean]
    simp
  let P : PhaseProfile := ⟨D,c,fun u => 1 + phaseWave n u, continuous_const.add (phaseWave_cont n),
    fun u => by have := abs_le.mp (phaseWave_bound n u); constructor <;> linarith,hm,hc⟩
  refine ⟨P,?_⟩
  have hE : P.moment = 1 - E n / 2 := by
    have he (u : Circle1) : P.F u ^ 2 / 2 = 1 + phaseWave n u - (1 - phaseWave n u ^ 2) / 2 := by
      change (1 + phaseWave n u)^2 / 2 = _
      ring
    unfold moment
    simp_rw [he]
    rw [integral_sub (show Integrable (fun u => 1 + phaseWave n u) haar1 from (integrable_const _).add hi)
      (show Integrable (fun u => (1 - phaseWave n u ^ 2) / 2) haar1 from ((continuous_const (y := (1:ℝ))).sub ((phaseWave_cont n).pow 2)).div_const 2 |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),hm,integral_div] <;> rfl
  rw [hE]
  exact hn

end PhaseProfile
end
end PolydiscLean

