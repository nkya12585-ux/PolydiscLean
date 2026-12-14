import PolydiscLean.TreeMeasure
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem treePoly_repr (Q : MvPolynomial (Fin 2) ℂ) :
    ∃ (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ), ∀ w, MvPolynomial.eval w Q = treePoly U f w := by
  classical
  let e : (Fin 2 →₀ ℕ) ↪ (ℕ × ℕ) := ⟨fun a => (a 0, a 1), by
    intro a b h
    change (a 0,a 1) = (b 0,b 1) at h
    ext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h⟩
  refine ⟨Q.support.map e,fun u => Q.coeff (Function.invFun e u),fun w => ?_⟩
  unfold treePoly
  rw [sum_map]
  conv_lhs => rw [Q.as_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  dsimp only
  rw [Function.leftInverse_invFun e.injective a,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two,← mul_assoc]
  rfl

theorem treePoly_cont (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) : Continuous (treePoly U f) :=
  continuous_finsetSum _ fun u _ =>
    (continuous_const.mul ((continuous_apply 0).pow u.1)).mul ((continuous_apply 1).pow u.2)

theorem treePoly_hardy (Q : MvPolynomial (Fin 2) ℂ) (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ)
    (he : ∀ w, MvPolynomial.eval w Q = treePoly U f w) :
    polyHardy 2 (fun w => MvPolynomial.eval w Q) = ENNReal.ofReal (∑ u ∈ U, ‖f u‖^2) := by
  have hd := differentiable_mvPolynomial_eval Q
  rw [hardy_closed_boundary hd.differentiableOn hd.continuous.continuousOn (by norm_num : (0:ℝ)<2),
    ← treePoly_parseval U f]
  have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow (torusMeasure 2) haar2 :=
    measurePreserving_finTwoArrow haar1
  let g := fun z : Torus2 => ‖treePoly U f ![boundaryPoint z.1,boundaryPoint z.2]‖^2
  have hg : Continuous g := by
    have h : Continuous (fun z : Torus2 => ![boundaryPoint z.1,boundaryPoint z.2]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_boundaryPoint.comp continuous_fst
      · exact continuous_boundaryPoint.comp continuous_snd
    exact ((treePoly_cont U f).comp h).norm.pow 2
  erw [ofReal_integral_eq_lintegral_ofReal (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← hmp.lintegral_comp hg.measurable.ennreal_ofReal]
  refine lintegral_congr fun u => ?_
  have hu : boundaryValues u = ![boundaryPoint (u 0),boundaryPoint (u 1)] := by
    ext i
    fin_cases i <;> rfl
  rw [ray_one_eq_boundaryValues,he,hu]
  simp only [g, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,
    ENNReal.rpow_two] <;> rfl

set_option maxHeartbeats 1000000 in
theorem treeMeasure_embedding {B D K L : ℕ} (hB : 2 * D + 2 ≤ B) (hBL : 4 * L < B)
    {t : ℝ} (ht : 0 < t) (hL : (2 : ℝ)^K * Real.exp (-t * L)^2 ≤ 1)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (a : ℂ))
    (Q : MvPolynomial (Fin 2) ℂ) :
    (∫⁻ w, ‖MvPolynomial.eval w Q‖ₑ ^ (2 : ℝ) ∂treeMeasure B K t c) ≤
      ENNReal.ofReal (2 * (fourierConstant + 1)) * polyHardy 2 (fun w => MvPolynomial.eval w Q) := by
  obtain ⟨U,f,he⟩ := treePoly_repr Q
  rw [treePoly_hardy Q U f he]
  have h := tree_full_estimate hB hBL ht hL c hc hF U f
  have hh := treeMeasure_integral B K t c (fun w => ‖treePoly U f w‖ ^ 2)
    ((treePoly_cont U f).norm.pow 2) (fun _ => sq_nonneg _)
  simp only [treePoly_eval,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] at hh
  simp only [he,ENNReal.rpow_two]
  rw [hh,mul_comm (ENNReal.ofReal (2 * (fourierConstant + 1))),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), mul_comm _ (2 * (fourierConstant + 1))]
  exact ENNReal.ofReal_le_ofReal h

end
end PolydiscLean

