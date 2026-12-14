import PolydiscLean.SchEvaluation
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

set_option maxHeartbeats 600000 in
theorem schComplexGeometric {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun a : Fin d → ℕ => schMonomial a z) (∏ j, (1-z j)⁻¹) := by
  induction d with
  | zero =>
    simpa [schMonomial] using hasSum_fintype (fun a : Fin 0 → ℕ => (1:ℂ))
  | succ d ih =>
    have ha := hasSum_geometric_of_norm_lt_one (hz 0)
    have hb := ih (z := fun j => z j.succ) (fun j => hz _)
    have hh := ha.mul hb (summable_mul_of_summable_norm
      (f := fun n : ℕ => z 0 ^ n) (g := fun a => schMonomial a (fun j : Fin d => z j.succ))
      ha.summable.norm hb.summable.norm)
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff]
    simpa only [Function.comp_def,schMonomial,Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ] using hh

theorem schKernel_mem {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    Memℓp (fun a => conj (schMonomial a w)) 2 := by
  have he : (∑' a, ‖schMonomial a w‖ₑ ^ 2) ≠ ∞ := by
    rw [schDiagonal_sum,schDiagonal]
    refine ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.mpr ?_
    have h : ‖w j‖ₑ ^ 2 < 1 := by
      rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
        (pow_lt_one₀ (norm_nonneg _) (hw j) (by decide))
    exact (tsub_pos_of_lt h).ne'
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_pow,toReal_eNorm,
    RCLike.norm_conj] using ENNReal.summable_toReal he

open Classical in
def schKernel (w : Fin d → ℂ) : schHardy d :=
  if hw : w ∈ polydisc d then ⟨_,schKernel_mem hw⟩ else 0

theorem schKernel_apply {w : Fin d → ℂ} (hw : w ∈ polydisc d) (a : Fin d → ℕ) :
    schKernel w a = conj (schMonomial a w) := by rw [schKernel,dif_pos hw]

theorem schKernel_basis {w : Fin d → ℂ} (hw : w ∈ polydisc d) (a : Fin d → ℕ) :
    ⟪schKernel w,schBasis a⟫_ℂ = schMonomial a w := by
  rw [schBasis,lp.inner_single_right,schKernel_apply hw]
  simp

theorem schKernel_inner {z w : Fin d → ℂ} (hz : z ∈ polydisc d) (hw : w ∈ polydisc d) :
    ⟪schKernel z,schKernel w⟫_ℂ = ∏ j, (1 - z j * conj (w j))⁻¹ := by
  have hm : (fun j => z j * conj (w j)) ∈ polydisc d := by
    intro j
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw j).le).trans_lt (hz j)
  refine (lp.hasSum_inner (𝕜 := ℂ) (schKernel z) (schKernel w)).unique ?_
  convert schComplexGeometric hm using 1
  funext a
  rw [schKernel_apply hz,schKernel_apply hw]
  simp [RCLike.inner_apply,schMonomial,mul_pow,prod_mul_distrib,map_prod,mul_comm]

end
end PolydiscLean
