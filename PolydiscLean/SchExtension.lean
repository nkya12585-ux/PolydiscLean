import PolydiscLean.SchUnit
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schFunction_bound {B : ℝ≥0∞}
    (h : ∀ x : schHardy d, ‖x‖ = 1 → eLpNorm (schFunction x) 2 μ ≤ B)
    (x : schHardy d) : eLpNorm (schFunction x) 2 μ ≤ B * ‖x‖ₑ := by
  by_cases hx : x = 0
  · subst x
    have hz : schFunction (0 : schHardy d) = 0 := by funext z; simp [schFunction]
    simp [hz]
  let c : ℂ := ‖x‖
  have hc : ‖c‖ = ‖x‖ := by simp [c]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne (norm_ne_zero_iff.mpr hx))
  let y := c⁻¹ • x
  have hn : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,norm_inv,hc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : schFunction x = c • schFunction y := by
    funext z
    have hy : c • y = x := smul_inv_smul₀ hc0 x
    rw [Pi.smul_apply,schFunction,schFunction,smul_eq_mul,← inner_smul_right,hy]
  rw [he,eLpNorm_const_smul,← ofReal_norm,hc,ofReal_norm,mul_comm]
  exact mul_le_mul' (h y hn) le_rfl

theorem schFunction_extend (hc : ∀ᵐ z ∂μ, z ∈ closedPolydisc d)
    (ho : ∀ᵐ z ∂μ, z ∈ polydisc d) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (h : ∀ x : schHardy d, ‖x‖ = 1 → eLpNorm (schFunction x) 2 μ ≤ B) :
    ∃ T, schExtends hc T := by
  have hm (x) : MemLp (schFunction x) 2 μ :=
    lt_of_le_of_lt (schFunction_bound h x)
      (ENNReal.mul_ne_top hB (by finiteness)).lt_top
  let V := fun x => (hm x).toLp (schFunction x)
  have he (x) : ⇑(V x) =ᵐ[μ] schFunction x := (hm x).coeFn_toLp
  let L : schHardy d →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := V
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [he (x+y),he x,he y,Lp.coeFn_add (V x) (V y)] with z hz hx hy ha
        change V (x+y) z = (V x + V y) z
        rw [hz,ha,Pi.add_apply,hx,hy]
        exact inner_add_right _ _ _
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [he (c • x),he x,Lp.coeFn_smul c (V x)] with z hz hx ha
        change V (c • x) z = (c • V x) z
        rw [hz,ha,Pi.smul_apply,hx]
        exact inner_smul_right _ _ _ }
  have hl (x) : ‖L x‖ ≤ B.toReal * ‖x‖ := by
    change ‖(hm x).toLp _‖ ≤ _
    rw [Lp.norm_toLp]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hB (by finiteness))
      (schFunction_bound h x)
    simpa only [ENNReal.toReal_mul,toReal_eNorm] using hh
  refine ⟨L.mkContinuous B.toReal hl,?_⟩
  intro a
  apply Lp.ext
  filter_upwards [he (schBasis a),ho,(schMonomial_mem hc a).coeFn_toLp] with z hz hoz hmz
  exact hz.trans ((schKernel_basis hoz a).trans hmz.symm)

end
end PolydiscLean

