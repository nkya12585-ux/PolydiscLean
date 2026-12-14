import PolydiscLean.PackMatrix
import Mathlib.Algebra.QuadraticDiscriminant
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def packAvg (g : Torus d → ℝ) (R : SchIndex d) :=
  ∫ x, packP R x * g x ∂torusMeasure d

theorem pack_cont_integrable {g : Torus d → ℝ} (hg : Continuous g) :
    Integrable g (torusMeasure d) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem packCS {f g : Torus d → ℝ} (hf : Continuous f) (hg : ∀ u : Torus d → ℝ, Continuous u → Integrable (fun x => u x*g x) (torusMeasure d))
    (hg₂ : Integrable (fun x => (g x)^2) (torusMeasure d)) :
    (∫ x, f x * g x ∂torusMeasure d)^2 ≤
      (∫ x, (f x)^2 ∂torusMeasure d) * ∫ x, (g x)^2 ∂torusMeasure d := by
  let μ := torusMeasure d
  have h (t : ℝ) : 0 ≤ (∫ x, (f x)^2 ∂μ)*(t*t) +
      ((∫ x, f x*g x ∂μ)*2)*t + ∫ x, (g x)^2 ∂μ := by
    have hi := (pack_cont_integrable (hf.pow 2)).mul_const (t*t)
    have hj := ((hg _ hf).mul_const 2).mul_const t
    erw [← integral_mul_const,← integral_mul_const,← integral_mul_const,
      ← integral_add hi hj,← integral_add (hi.add hj) hg₂]
    exact integral_nonneg fun x => by simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply]; nlinarith only [sq_nonneg (f x*t+g x)]
  have hh := discrim_le_zero h
  unfold discrim μ at hh
  linarith

theorem packDual (s : Finset (SchIndex d)) (w : SchIndex d → ℝ)
    {g : Torus d → ℝ} (hg : ∀ u : Torus d → ℝ, Continuous u → Integrable (fun x => u x*g x) (torusMeasure d))
    (hg₂ : Integrable (fun x => (g x)^2) (torusMeasure d)) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ f : SchIndex d → ℝ,
      ∑ i ∈ s, ∑ j ∈ s, w i * f i * (w j * f j) * packGram i j ≤
        C * ∑ i ∈ s, w i * (f i)^2) :
    ∑ i ∈ s, w i * (packAvg g i)^2 ≤ C * ∫ x, (g x)^2 ∂torusMeasure d := by
  let f := packAvg g
  let u := fun i x => (w i * f i) * packP i x
  let G := fun x => ∑ i ∈ s, u i x
  let μ := torusMeasure d
  have hu (i) : Continuous (u i) := continuous_const.mul (packP_cont i)
  have hG : Continuous G := continuous_finsetSum _ fun i _ => hu i
  have he : (∫ x, G x * g x ∂μ) = ∑ i ∈ s, w i * (f i)^2 := by
    simp only [G,sum_mul]
    erw [integral_finsetSum _ (fun i _ => hg _ (hu i))]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.mul_apply,u,mul_assoc,integral_const_mul,sq,f,packAvg,μ]
  have h₂ : (∫ x, (G x)^2 ∂μ) ≤ C * ∑ i ∈ s, w i * (f i)^2 := by
    refine le_trans ?_ (h f)
    simp only [sq,G]
    simp_rw [sum_mul,mul_sum]
    have hi (i j) : Integrable (fun x => u i x * u j x) μ :=
      pack_cont_integrable ((hu i).mul (hu j))
    erw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    refine sum_le_sum fun i _ => ?_
    erw [integral_finsetSum _ (fun j _ => hi i j)]
    refine sum_le_sum fun j _ => ?_
    unfold u packGram μ
    simp_rw [mul_mul_mul_comm (w i * f i) (packP i _) (w j * f j) (packP j _),integral_const_mul]
    exact le_rfl
  by_cases hz : ∑ i ∈ s, w i * (f i)^2 ≤ 0
  · exact hz.trans (mul_nonneg hc (integral_nonneg fun _ => sq_nonneg _))
  have ht : (∫ x, G x * g x ∂μ)^2 ≤ (∫ x, (G x)^2 ∂μ) * ∫ x, (g x)^2 ∂μ := by
    exact packCS hG hg hg₂
  rw [he] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_right h₂ (integral_nonneg fun x => sq_nonneg (g x)))
  rw [sq,mul_right_comm C,mul_comm (C * _)] at hs
  exact le_of_mul_le_mul_left hs (lt_of_not_ge hz)

end
end PolydiscLean



