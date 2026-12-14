import PolydiscLean.TreeFullEstimate
import PolydiscLean.TheoremTwoAnalytic
open MeasureTheory Finset AddCircle
namespace PolydiscLean
noncomputable section

def treeTorus (B K : ℕ) (t : ℝ) (i : ℕ) (z : Torus2) : Fin 2 → ℂ :=
  ![(treeRadius t (freq B K 0 i) : ℂ) * boundaryPoint z.1,
    (treeRadius t (revFreq B K 0 i) : ℂ) * boundaryPoint z.2]

theorem treeTorus_continuous (B K : ℕ) (t : ℝ) (i : ℕ) : Continuous (treeTorus B K t i) := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_const.mul (continuous_boundaryPoint.comp continuous_fst)
  · exact continuous_const.mul (continuous_boundaryPoint.comp continuous_snd)

theorem treeTorus_mem {B K : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (i : ℕ) (z : Torus2) :
    treeTorus B K t i z ∈ polydisc 2 := by
  have h (M : ℕ) (hm : 0 < M) (x : Circle1) : ‖(treeRadius t M : ℂ) * boundaryPoint x‖ < 1 := by
    obtain ⟨ha,hb⟩ := treeRadius_range ht hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _,mul_one]
    exact hb
  intro j
  fin_cases j
  · exact h (freq B K 0 i) (pow_pos hB _) _
  · exact h (revFreq B K 0 i) (pow_pos hB _) _

theorem tree_char_nat (n : ℕ) (x : Circle1) : fourier (n : ℤ) x = boundaryPoint x ^ n := by
  induction n with
  | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,pow_succ]; rfl

def treePoly (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) (w : Fin 2 → ℂ) :=
  ∑ u ∈ U, f u * w 0 ^ u.1 * w 1 ^ u.2

theorem treePoly_eval (B K : ℕ) (t : ℝ) (i : ℕ) (U : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → ℂ) (z : Torus2) :
    treePoly U f (treeTorus B K t i z) =
      poly (U.map treeIndex) (treeCoeff B K t i f) z := by
  unfold treePoly poly
  rw [sum_map]
  refine sum_congr rfl fun u _ => ?_
  rw [treeCoeff,treeNat_index]
  change ((f u * ((treeRadius t (freq B K 0 i) : ℂ) * boundaryPoint z.1) ^ u.1) *
    ((treeRadius t (revFreq B K 0 i) : ℂ) * boundaryPoint z.2) ^ u.2) =
      f u * treeDamping B K t i u * char2 u.1 u.2 z
  rw [treeDamping,char2,tree_char_nat,tree_char_nat,mul_pow,mul_pow]
  push_cast
  ring

theorem treePoly_parseval (U : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) :
    (∫ z : Torus2, ‖treePoly U f ![boundaryPoint z.1,boundaryPoint z.2]‖^2 ∂haar2) =
      ∑ u ∈ U, ‖f u‖^2 := by
  have he (z : Torus2) : treePoly U f ![boundaryPoint z.1,boundaryPoint z.2] =
      poly (U.map treeIndex) (f ∘ treeNat) z := by
    unfold treePoly poly
    rw [sum_map]
    refine sum_congr rfl fun u _ => ?_
    rw [Function.comp_apply,treeNat_index]
    change f u * boundaryPoint z.1 ^ u.1 * boundaryPoint z.2 ^ u.2 = f u * char2 u.1 u.2 z
    rw [char2,tree_char_nat,tree_char_nat,mul_assoc]
  simp_rw [he]
  rw [parseval2,sum_map]
  simp only [Function.comp_apply,treeNat_index]

end
end PolydiscLean
