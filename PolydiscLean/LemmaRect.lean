import PolydiscLean.RectangleFamily
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

set_option maxHeartbeats 700000 in
theorem window_le_rectanglePower {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) → ∀ s : ℝ,
      oneCoordinateTestPowerConstantTotal μ p s ≤ C * rectanglePower μ s := by
  obtain ⟨K,hK,H⟩ := chain_family_output
  obtain ⟨L,hL,HL⟩ := eq_max (r := 1) zero_lt_one (by linarith : 1 < p) one_lt_two
  let D := L * ENNReal.ofReal (2*3) ^ (p/1)
  have hD : D ≠ ∞ := ENNReal.mul_ne_top hL
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  let C := ENNReal.ofReal (p/2) * K * D
  have hC : C ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hD
  refine ⟨C+1,by finiteness,?_⟩
  intro μ hμ s
  by_cases hr : rectanglePower μ s = ∞
  · rw [hr,ENNReal.mul_top (by positivity : C+1 ≠ 0)]
    exact le_top
  refine iSup_le fun j => ?_
  unfold oneCoordinateTestPowerConstant
  refine iInf_le_of_le ⟨C * rectanglePower μ s,?_⟩ (mul_le_mul' le_self_add le_rfl)
  intro N a t v ht hv
  choose P hP using hv
  let f := fun i z => v i (oneVector z)
  have hf (i) : Differentiable ℂ (f i) := by
    unfold f
    rw [hP]
    exact (differentiable_mvPolynomial_eval (P i)).comp
      (differentiable_pi.mpr fun _ => differentiable_id)
  let G := fun i z => chainValue a t (p/2) (fun k => f k z) i
  have hg (i) : Continuous (G i) ∧ PeakMeanControl (G i) :=
    chainValue_control (a := a) (t := t) (by linarith : 1 ≤ p/2) hf i
  have he (w : Fin 1 → ℂ) (i) : G i (w 0) = chainValue a t (p/2) (fun k => v k w) i := by
    simp only [G,f,oneVector_eval]
  let ν := (torusMeasure 1).map boundaryValues
  have h₁ := H a t p s hp ht μ hμ hr j v G (fun i => (hg i).1) (fun i => (hg i).2) he
  have h₂ := HL ν N a t v 3 (by norm_num) (fun i => ⟨(ht i).1,(ht i).2.2⟩)
  have h₃ : arcFamilyPower ν p (fun i => circleArc (a i) (t i)) v ≤
      arcFamilyPower ν p (fun i => expandedArc (a i) (t i) 1) v := by
    refine lintegral_mono fun w => lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => ?_) (by linarith)
    exact Set.indicator_le_indicator_of_subset
      (circleArc_subset_expandedArc (a i) (t i) (ht i).2.2) (fun _ => zero_le) x
  refine h₁.trans ((mul_le_mul' le_rfl (h₂.trans (mul_le_mul' le_rfl h₃))).trans_eq ?_)
  unfold C D ν
  ac_rfl

theorem lemma_rect {p : ℝ} (hp : 2 ≤ p) :
    ∃ K L : ℝ≥0∞, K ≠ ∞ ∧ L ≠ ∞ ∧ ∀ μ : Measure (Fin 2 → ℂ),
      (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) → ∀ s : ℝ,
      oneCoordinateTestPowerConstantTotal μ p s ≤ K * rectanglePower μ s ∧
      rectanglePower μ s ≤ L * oneCoordinateTestPowerConstantTotal μ p s := by
  obtain ⟨K,hK,H⟩ := window_le_rectanglePower hp
  obtain ⟨L,hL,H'⟩ := rectanglePower_le_window (by linarith : 0 < p)
  exact ⟨K,L,hK,hL,fun μ hμ s => ⟨H μ hμ s,H' μ hμ s⟩⟩

end
end PolydiscLean
