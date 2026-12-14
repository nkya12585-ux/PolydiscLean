import PolydiscLean.EvenSplit
open MeasureTheory Set Filter
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def evenMass (k : ℕ) (f : Torus2 → ℂ) := ∫ x, ‖f x‖^(2*(k+1)) ∂haar2

theorem evenMass_nonneg (k f) : 0 ≤ evenMass k f :=
  integral_nonneg fun _ => by positivity

theorem even_pointwise (a b : ℂ) (k : ℕ) :
    ‖a‖^(2*(k+1))+‖b‖^(2*(k+1)) ≤
      4 * (a^(k+1)*conj (b^(k+1))).re + 2*evenCost k * ‖a-b‖^(2*(k+1)) := by
  have h := even_split a b k
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
    norm_pow,norm_pow,← pow_mul,← pow_mul,mul_comm (k+1) 2] at h
  linarith

theorem even_orthogonal {a b : Torus2 → ℂ} (ha : Continuous a) (hb : Continuous b)
    {k : ℕ} (ho : (∫ x, a x^(k+1)*conj (b x^(k+1)) ∂haar2) = 0) :
    evenMass k a + evenMass k b ≤ 2*evenCost k * evenMass k (fun x => a x-b x) := by
  let v := fun x => a x^(k+1)*conj (b x^(k+1))
  have hv : Integrable v haar2 := ((ha.pow _).mul
    (Complex.continuous_conj.comp (hb.pow _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, (v x).re ∂haar2) = 0 := by
    have hh := integral_re hv
    rw [show (∫ x, v x ∂haar2) = 0 from ho,map_zero] at hh
    exact hh
  have hu : Integrable (fun x => (v x).re) haar2 := hv.re
  have hi : Integrable (fun x => ‖a x-b x‖^(2*(k+1))) haar2 :=
    compact_integrable ((ha.sub hb).norm.pow _)
  have hm := integral_mono (μ := haar2)
    ((compact_integrable (ha.norm.pow (2*(k+1)))).add (compact_integrable (hb.norm.pow (2*(k+1)))))
    ((hu.const_mul 4).add (hi.const_mul (2*evenCost k))) (fun x => even_pointwise _ _ k)
  rw [integral_add' (compact_integrable (ha.norm.pow _)) (compact_integrable (hb.norm.pow _)),
    integral_add' (hu.const_mul 4) (hi.const_mul _),integral_const_mul,integral_const_mul,he,
    mul_zero,zero_add] at hm
  exact hm

end
end PolydiscLean
