import PolydiscLean.PhaseCayley
open Set
namespace PolydiscLean
noncomputable section

inductive PositivePoles : (ℂ → ℂ) → ℝ → Prop
  | atom (a : ℂ) (ha : ‖a‖ = 1) : PositivePoles (phasePole a) 1
  | scale {U : ℂ → ℂ} {A : ℝ} (c : ℝ) (hc : 0 ≤ c) (h : PositivePoles U A) :
      PositivePoles (fun z => (c : ℂ) * U z) (c*A)
  | add {U V : ℂ → ℂ} {A B : ℝ} (h : PositivePoles U A) (k : PositivePoles V B) :
      PositivePoles (fun z => U z + V z) (A+B)

namespace PositivePoles
variable {U V : ℂ → ℂ} {A B : ℝ}

theorem nonneg (h : PositivePoles U A) : 0 ≤ A := by
  induction h with
  | atom => exact zero_le_one
  | scale _ hc _ ih => exact mul_nonneg hc ih
  | add _ _ ih ik => exact add_nonneg ih ik

theorem center (h : PositivePoles U A) : U 0 = (A : ℂ) := by
  induction h with
  | atom a ha => simp [phasePole,ne_zero_of_norm_ne_zero (show ‖a‖ ≠ 0 by rw [ha]; norm_num)]
  | scale _ _ _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]

theorem diff (h : PositivePoles U A) : DifferentiableOn ℂ U unitDisc := by
  induction h with
  | atom _ ha => exact phasePole_diff ha
  | scale c _ _ ih => exact (differentiable_const (c : ℂ)).differentiableOn.mul ih
  | add _ _ ih ik => exact ih.add ik

theorem real_nonneg (h : PositivePoles U A) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (U z).re := by
  induction h with
  | atom a ha =>
    rw [phasePole_real,ha]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
  | scale c hc _ ih => simpa [Complex.mul_re] using mul_nonneg hc ih
  | add _ _ ih ik => exact add_nonneg ih ik

theorem real_zero (h : PositivePoles U A) {z : ℂ} (hz : ‖z‖ = 1) : (U z).re = 0 := by
  induction h with
  | atom a ha => rw [phasePole_real,ha,hz,sub_self,zero_div]
  | scale c hc _ ih => simp [Complex.mul_re,ih]
  | add _ _ ih ik => simp [ih,ik]

set_option maxHeartbeats 1000000 in
theorem finite_bad (h : PositivePoles U A) : {z | ¬ ContinuousAt U z}.Finite := by
  induction h with
  | atom a ha =>
    refine (finite_singleton a).subset fun z hz => ?_
    by_contra h
    change z ≠ a at h
    change ¬ ContinuousAt (fun w => (a+w)/(a-w)) z at hz
    have ha' : ContinuousAt (fun _ : ℂ => a) z := continuousAt_const
    exact hz ((ha'.add continuousAt_id).div (ha'.sub continuousAt_id) (sub_ne_zero.mpr h.symm))
  | scale _ _ _ ih =>
    exact ih.subset fun z hz hh => hz (continuousAt_const.mul hh)
  | add _ _ ih ik =>
    refine (ih.union ik).subset fun z hz => ?_
    by_contra h
    rw [Set.mem_union] at h
    have h₁ := not_or.mp h
    exact hz ((not_not.mp h₁.1).add (not_not.mp h₁.2))

end PositivePoles

end
end PolydiscLean

