import PolydiscLean.SchUpper
open MeasureTheory Finset
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schTest (R : SchIndex d) : schHardy d :=
  (∏ j, (Real.sqrt (1 - ‖schNode (R j)‖ ^ 2) : ℂ)) • schKernel (schCenter R)

theorem schTest_eval (R : SchIndex d) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    ⟪schKernel z,schTest R⟫_ℂ = schWeight R z := by
  rw [schTest,inner_smul_right,schKernel_inner hz (schCenter_mem R),← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [schFactorK,schDenom,div_eq_mul_inv,mul_comm (z j)]
  rfl

theorem schTest_norm (R : SchIndex d) : ‖schTest R‖ = 1 := by
  have he : ⟪schTest R,schTest R⟫_ℂ = 1 := by
    conv_lhs => lhs; rw [schTest]
    rw [inner_smul_left,schTest_eval R (schCenter_mem R),schWeight,map_prod,← prod_mul_distrib]
    refine prod_eq_one fun j _ => ?_
    rw [Complex.conj_ofReal,schFactorK,← mul_div_assoc,← sq,← Complex.ofReal_pow,
      Real.sq_sqrt (schNode_pos _).le,schDenom,schCenter,Complex.conj_mul']
    have hp := (Complex.ofReal_ne_zero.mpr (schNode_pos (R j)).ne')
    rw [Complex.ofReal_sub,Complex.ofReal_one] at hp ⊢
    push_cast at hp ⊢
    exact div_self hp
  have hn := congrArg norm he
  rw [inner_self_eq_norm_sq_to_K,norm_pow,norm_one] at hn
  change ‖(‖schTest R‖ : ℂ)‖ ^ 2 = 1 at hn
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hn
  nlinarith [norm_nonneg (schTest R)]

theorem schFactor_lower {i : DyadicIndex} {z : ℂ} (hz : z ∈ schDiscCell i) :
    1/36 ≤ scaleWidth i.1 * ‖schFactorK i z‖ ^ 2 := by
  have ht := scaleWidth_pos i.1
  have hl := scaleWidth_le_one i.1
  obtain ⟨ha,hb⟩ := schDenom_range hz
  have h1 : scaleWidth i.1 ≤ 1 - ‖schNode i‖ ^ 2 := by rw [schNode_norm]; nlinarith
  rw [schFactorK,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (schNode_pos _).le,← mul_div_assoc,le_div_iff₀ (pow_pos (ht.trans_le ha) _)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,mul_le_mul_of_nonneg_left h1 ht.le]

def schLower (d : ℕ) := ENNReal.ofReal ((1/36:ℝ)^d)

theorem schLower_pos (d : ℕ) : 0 < schLower d := ENNReal.ofReal_pos.mpr (by positivity)

theorem schTest_lower {R : SchIndex d} {z : Fin d → ℂ} (hz : z ∈ schCell R) :
    schLower d ≤ ENNReal.ofReal (schVolume R) * ‖⟪schKernel z,schTest R⟫_ℂ‖ₑ^2 := by
  rw [schTest_eval R (schCell_open hz),← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (schVolume_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  rw [schWeight,norm_prod,← prod_pow,schVolume,← prod_mul_distrib]
  simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod₀ (s := (univ : Finset (Fin d)))
    (fun _ _ => by norm_num : ∀ j ∈ (univ : Finset (Fin d)), (0:ℝ) ≤ 1/36)
    (fun j _ => schFactor_lower (hz j))

end
end PolydiscLean

