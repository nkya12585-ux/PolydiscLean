import PolydiscLean.DiscShift
open MeasureTheory Set Metric AddCircle
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem discTurn_nat {a : ℂ} (ha : ‖a‖ < 1) (n : ℕ) :
    (∫ x, fourier (n:ℤ) (discTurn a ha x) ∂haar1) =
      ∫ x, discPoisson a x • fourier (n:ℤ) x ∂haar1 := by
  have hc : AnalyticOnNhd ℂ (fun z => discShift a z ^ n) (closedBall 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact fun z hz => (discShift_diff ha z hz).pow _
  have hd : DiffContOnCl ℂ (fun z => discShift a z ^ n) (ball 0 |(1:ℝ)|) :=
    ⟨hc.differentiableOn.mono ball_subset_closedBall,
      hc.continuousOn.mono closure_ball_subset_closedBall⟩
  have h := hd.circleAverage
  rw [circleAverage_rot] at h
  simp only [Complex.ofReal_one,one_mul,discShift_zero] at h
  simp only [schFourier_nat,discTurn_apply]
  exact h.trans (discPoisson_average (f := fun z => z^n) (by fun_prop) ha).symm

theorem discTurn_fourier {a : ℂ} (ha : ‖a‖ < 1) (n : ℤ) :
    (∫ x, fourier n (discTurn a ha x) ∂haar1) =
      ∫ x, discPoisson a x • fourier n x ∂haar1 := by
  rcases n.eq_nat_or_neg with ⟨m,rfl | rfl⟩
  · exact discTurn_nat ha m
  · have hh := congrArg (starRingEnd ℂ) (discTurn_nat ha m)
    simpa only [fourier_neg,← integral_conj,Complex.real_smul,map_mul,Complex.conj_ofReal] using hh


end
end PolydiscLean
