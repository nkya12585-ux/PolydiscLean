import PolydiscLean.DiscPoisson
import PolydiscLean.SchSmall
import Mathlib.MeasureTheory.Integral.Pi
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schTorus (x : Torus d) := fun j => boundaryPoint (x j)
def schPoisson (w : Fin d → ℂ) (x : Torus d) := ∏ j, discPoisson (w j) (x j)
def schPolynomial (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) (z : Fin d → ℂ) :=
  ∑ a ∈ s, c a * schMonomial a z

theorem schTorus_continuous : Continuous (schTorus (d := d)) :=
  continuous_pi fun j => continuous_boundaryPoint.comp (continuous_apply j)

theorem schPolynomial_continuous (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    Continuous (schPolynomial s c) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (schMonomial_diff a).continuous

theorem schPoisson_continuous {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    Continuous (schPoisson w) :=
  continuous_finsetProd _ fun j _ => (continuous_discPoisson (hw j)).comp (continuous_apply j)

theorem schPoisson_mass {w : Fin d → ℂ} (hw : w ∈ polydisc d) :
    ∫ x, schPoisson w x ∂torusMeasure d = 1 := by
  unfold schPoisson
  rw [torusMeasure,integral_fintype_prod_eq_prod (fun j => discPoisson (w j))]
  exact prod_eq_one fun j _ => discPoisson_mass (hw j)

theorem schPoisson_monomial {w : Fin d → ℂ} (hw : w ∈ polydisc d) (a : Fin d → ℕ) :
    (∫ x, (schPoisson w x : ℂ) * schMonomial a (schTorus x) ∂torusMeasure d) =
      schMonomial a w := by
  simp only [schPoisson,schMonomial,schTorus,Complex.ofReal_prod,← prod_mul_distrib]
  rw [torusMeasure,integral_fintype_prod_eq_prod
    (fun j x => (discPoisson (w j) x : ℂ) * boundaryPoint x ^ a j)]
  refine prod_congr rfl fun j _ => ?_
  simpa only [Complex.real_smul] using discPoisson_average
    (f := fun z => z ^ a j) (by fun_prop) (hw j)

theorem schPoisson_reproduce {w : Fin d → ℂ} (hw : w ∈ polydisc d)
    (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    (∫ x, (schPoisson w x : ℂ) * schPolynomial s c (schTorus x) ∂torusMeasure d) =
      schPolynomial s c w := by
  simp only [schPolynomial,mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm _ (c a),integral_const_mul,schPoisson_monomial hw]
  · intro a _
    exact ((Complex.continuous_ofReal.comp (schPoisson_continuous hw)).mul (continuous_const.mul
      ((schMonomial_diff a).continuous.comp schTorus_continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem schPoisson_square {w : Fin d → ℂ} (hw : w ∈ polydisc d)
    (s : Finset (Fin d → ℕ)) (c : (Fin d → ℕ) → ℂ) :
    ‖schPolynomial s c w‖^2 ≤
      ∫ x, schPoisson w x * ‖schPolynomial s c (schTorus x)‖^2 ∂torusMeasure d := by
  let F := fun x => schPolynomial s c (schTorus x)
  let A := ‖schPolynomial s c w‖
  have hf : Continuous F := (schPolynomial_continuous s c).comp schTorus_continuous
  have hp := schPoisson_continuous hw
  have hn (x) : 0 ≤ schPoisson w x := prod_nonneg fun j _ => (discPoisson_pos (hw j) _).le
  have hi {f : Torus d → ℝ} (h : Continuous f) : Integrable f (torusMeasure d) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : A ≤ ∫ x, schPoisson w x * ‖F x‖ ∂torusMeasure d := by
    unfold A
    rw [← schPoisson_reproduce hw s c]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x)]
  have h2 : (∫ x, 2*A*(schPoisson w x * ‖F x‖) ∂torusMeasure d) ≤
      ∫ x, schPoisson w x * ‖F x‖^2 + A^2 * schPoisson w x ∂torusMeasure d := by
    refine integral_mono (hi (continuous_const.mul (hp.mul hf.norm)))
      (hi ((hp.mul (hf.norm.pow 2)).add (continuous_const.mul hp))) fun x => ?_
    nlinarith [mul_nonneg (hn x) (sq_nonneg (‖F x‖ - A))]
  rw [integral_const_mul,integral_add (hi (f := fun x => schPoisson w x * ‖F x‖ ^ 2) (hp.mul (hf.norm.pow 2))) (hi (f := fun x => A^2 * schPoisson w x) (continuous_const.mul hp)),
    integral_const_mul,schPoisson_mass hw] at h2
  change A^2 ≤ ∫ x, schPoisson w x * ‖F x‖^2 ∂torusMeasure d
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ A from norm_nonneg _)]

end
end PolydiscLean

