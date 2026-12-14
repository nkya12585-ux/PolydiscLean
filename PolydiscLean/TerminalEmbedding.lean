import PolydiscLean.TentCutoff
open MeasureTheory Finset Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem treeTorus_contraction {B : ℕ} (hb : 1 ≤ B) {t : ℝ} (ht : 0 < t) (K i : ℕ)
    (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (∫ z, ‖treePoly U f (treeTorus B K t i z)‖ ^ 2 ∂haar2) ≤ ∑ u ∈ U, ‖f u‖ ^ 2 := by
  simp_rw [treePoly_eval]
  rw [parseval2,sum_map]
  refine sum_le_sum fun u _ => ?_
  simp only [treeCoeff,treeNat_index,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _)
    (treeDamping_bounds hb ht _ _ _).1) _

namespace PhaseProfile
variable (P : PhaseProfile)

theorem terminal_embedding (H : PhaseData) {B K L : ℕ} (hb : 2*P.D+2 ≤ B) (hl : 4*L < B)
    {t : ℝ} (ht : 0 < t) (hL : (2:ℝ)^K * Real.exp (-t * L)^2 ≤ 1)
    (hc : ∀ i z, |P.angularLaw H B K i K z - ‖weight B K i P.c z‖| ≤ 1/100)
    (Q : MvPolynomial (Fin 2) ℂ) :
    P.terminalMean H B K t (fun w => ‖MvPolynomial.eval w Q‖^2) ≤
      (2*(fourierConstant+1) + 1/100) * (polyHardy 2 (fun w => MvPolynomial.eval w Q)).toReal := by
  obtain ⟨U,f,he⟩ := treePoly_repr Q
  rw [treePoly_hardy Q U f he,ENNReal.toReal_ofReal (sum_nonneg fun _ _ => sq_nonneg _)]
  simp_rw [he]
  have h := P.terminalMean_comparison H (by omega : 1 ≤ B) K t hc
    (fun w => ‖treePoly U f w‖^2) ((treePoly_cont U f).norm.pow 2) (fun _ => sq_nonneg _)
    (fun i => treeTorus_contraction (by omega : 1 ≤ B) ht K i U f)
  have hh := tree_full_estimate hb hl ht hL P.c P.dc P.bound U f
  simp_rw [treePoly_eval] at h
  linarith [(abs_le.mp h).2]

end PhaseProfile
end
end PolydiscLean
