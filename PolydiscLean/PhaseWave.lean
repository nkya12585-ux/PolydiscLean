import PolydiscLean.TreePhase
open MeasureTheory Filter AddCircle
open scoped Topology
namespace PolydiscLean
noncomputable section

def phaseWave : ℕ → Circle1 → ℝ
  | 0, x => (fourier 1 x).re
  | n+1, x => phaseWave n x * (3 - phaseWave n x ^ 2) / 2

theorem phaseWave_cont (n : ℕ) : Continuous (phaseWave n) := by
  induction n with
  | zero => exact Complex.continuous_re.comp (fourier 1).continuous
  | succ n ih => exact (ih.mul (continuous_const.sub (ih.pow 2))).div_const _

theorem phaseWave_bound (n : ℕ) (x : Circle1) : |phaseWave n x| ≤ 1 := by
  induction n with
  | zero =>
    rw [phaseWave]
    exact (Complex.abs_re_le_norm _).trans_eq (by rw [fourier_one,Circle.norm_coe])
  | succ n ih =>
    have h := abs_le.mp ih
    have ha := mul_nonneg (sq_nonneg (phaseWave n x - 1)) (show 0 ≤ phaseWave n x + 2 by linarith)
    have hb := mul_nonneg (sq_nonneg (phaseWave n x + 1)) (show 0 ≤ 2 - phaseWave n x by linarith)
    rw [phaseWave,abs_le]
    constructor <;> nlinarith

theorem phaseWave_flip (n : ℕ) (x : Circle1) :
    phaseWave n (x + ((1/2 : ℝ) : Circle1)) = -phaseWave n x := by
  induction n with
  | zero =>
    have h := fourier_add_half_inv_index (by decide : (1 : ℤ) ≠ 0) (zero_lt_one : (0:ℝ)<1) x
    simpa [phaseWave] using congrArg Complex.re h
  | succ n ih =>
    simp only [phaseWave,ih]
    ring

theorem phaseWave_mean (n : ℕ) : (∫ x, phaseWave n x ∂haar1) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := haar1) (phaseWave_flip n)

theorem phaseWave_start : ∀ᵐ x ∂haar1, phaseWave 0 x ≠ 0 := by
  have h (a : ℂ) : ∀ᵐ x ∂haar1, fourier 1 x ≠ a := by
    have hi : Function.Injective (fun x : Circle1 => fourier 1 x) := by
      intro x y he
      apply injective_toCircle one_ne_zero
      apply Subtype.ext
      simpa only [fourier_one] using he
    by_cases ha : ∃ x : Circle1, fourier 1 x = a
    · obtain ⟨x,rfl⟩ := ha
      have hx : ∀ᵐ y ∂haar1, y ≠ x := by simp [ae_iff,measure_singleton]
      exact hx.mono fun y hy he => hy (hi he)
    · exact Eventually.of_forall fun x hx => ha ⟨x,hx⟩
  filter_upwards [h Complex.I,h (-Complex.I)] with x hx hy
  intro he
  rw [phaseWave] at he
  have hm : ‖fourier 1 x‖ = 1 := by rw [fourier_one,Circle.norm_coe]
  have hsq := Complex.sq_norm (fourier 1 x)
  rw [hm,Complex.normSq_apply,he] at hsq
  rcases (sq_eq_one_iff.mp (show (fourier 1 x).im ^ 2 = 1 by nlinarith)) with hi|hi
  · exact hx (Complex.ext (by simpa using he) (by simpa using hi))
  · exact hy (Complex.ext (by simpa using he) (by simpa using hi))

theorem phaseWave_error (n : ℕ) (x : Circle1) : 0 ≤ 1 - phaseWave n x ^ 2 :=
  sub_nonneg.mpr (by nlinarith [abs_le.mp (phaseWave_bound n x)])

theorem phaseWave_limit : ∀ᵐ x ∂haar1,
    Tendsto (fun n => 1 - phaseWave n x ^ 2) atTop (𝓝 0) := by
  filter_upwards [phaseWave_start] with x hx
  let b := 1 - phaseWave 0 x ^ 2
  have hb : 0 ≤ b := phaseWave_error 0 x
  have hb' : b < 1 := sub_lt_self _ (sq_pos_of_ne_zero hx)
  have h (n : ℕ) : 1 - phaseWave n x ^ 2 ≤ b ^ (n+1) := by
    induction n with
    | zero => simp [b]
    | succ n ih =>
      have hh : 1 - phaseWave (n+1) x ^ 2 ≤ (1 - phaseWave n x ^ 2)^2 := by
        rw [phaseWave]
        nlinarith [sq_nonneg (phaseWave n x * (1-phaseWave n x ^ 2))]
      refine hh.trans ((pow_le_pow_left₀ (phaseWave_error n x) ih 2).trans ?_)
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hb hb'.le (by omega)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').comp (tendsto_add_atTop_nat 1))
    (fun n => phaseWave_error n x) h

theorem phaseWave_mean_limit :
    Tendsto (fun n => ∫ x, 1 - phaseWave n x ^ 2 ∂haar1) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := haar1)
    (F := fun n x => 1 - phaseWave n x ^ 2) (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (continuous_const.sub ((phaseWave_cont n).pow 2)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (phaseWave_error n x)]
      exact sub_le_self _ (sq_nonneg _)) phaseWave_limit
  simpa using h

end
end PolydiscLean

