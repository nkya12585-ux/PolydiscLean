import PolydiscLean.Center
open MeasureTheory
open scoped ENNReal
namespace PolydiscLean

theorem disc_area {p c : ℝ} (hp : 0 < p) (hc : 7 ≤ c) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g unitDisc →
    hardyPower p g ≤ C * (‖g 0‖ₑ ^ p + areaPower p (cone c) (deriv g)) ∧
    ‖g 0‖ₑ ^ p + areaPower p (cone c) (deriv g) ≤ C * hardyPower p g := by
  obtain ⟨A,_,a⟩ := radial_cone p c hp (by linarith)
  let M := ENNReal.ofReal A
  let P := (2:ℝ≥0∞)^p
  let Q := (32:ℝ≥0∞)^(p/2)
  let X := P * (1 + M)
  let Y := P + Q * (M * (P * (1 + P)))
  refine ⟨max X Y,by unfold X Y P Q M; finiteness,?_⟩
  intro g hg
  let f := fun z => g z - g 0
  have hf : DifferentiableOn ℂ f unitDisc := hg.sub_const _
  have h0 : f 0 = 0 := sub_self _
  have hd : deriv f = deriv g := deriv_sub_const_fun _
  obtain ⟨l,r⟩ := a f hf h0
  let H := hardyPower p g
  let Z := ‖g 0‖ₑ ^ p
  let E := areaPower p (cone c) (deriv g)
  have v : Z ≤ P * H := center_value hp hg
  have u : hardyPower p f ≤ P * (H + Z) := by
    simpa only [f,sub_eq_add_neg,enorm_neg] using hardy_add_const hp g (-g 0)
  have w : H ≤ P * (hardyPower p f + Z) := by
    simpa only [f,sub_add_cancel] using hardy_add_const hp f (g 0)
  have t : hardyPower p f ≤ M * E := by
    have b := radial_le_deriv f hp c
    rw [hd] at b
    exact l.trans (mul_le_mul' le_rfl b)
  constructor
  · refine w.trans (le_trans ?_ (mul_le_mul' (le_max_left X Y) le_rfl))
    change P * (hardyPower p f + Z) ≤ P * (1 + M) * (Z + E)
    rw [mul_assoc,add_mul,one_mul,add_comm (hardyPower p f)]
    exact mul_le_mul' le_rfl (add_le_add le_self_add
      (t.trans (mul_le_mul' le_rfl le_add_self)))
  · have e : E ≤ Q * (M * (P * (1 + P))) * H := by
      have b := reverse_power hp hc hf
      rw [hd] at b
      rw [mul_assoc,mul_assoc,mul_assoc,add_mul,one_mul]
      exact b.trans (mul_le_mul' le_rfl (r.trans (mul_le_mul' le_rfl
        (u.trans (mul_le_mul' le_rfl (add_le_add le_rfl v))))))
    refine le_trans ?_ (mul_le_mul' (le_max_right X Y) le_rfl)
    unfold Y
    rw [add_mul]
    exact add_le_add v e
end PolydiscLean
