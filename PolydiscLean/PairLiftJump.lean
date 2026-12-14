import PolydiscLean.PairLiftDense
open MeasureTheory Set Filter
open scoped Topology Polynomial
namespace PolydiscLean
noncomputable section

def PairPoly (p : DiscPoint → DiscPoint) :=
  ∀ j, ∃ P : DiscTest, ∀ w, p w j = MvPolynomial.eval w P

theorem PairPoly.diff {p : DiscPoint → DiscPoint} (hp : PairPoly p) :
    Differentiable ℂ p := by
  apply differentiable_pi.mpr
  intro j
  obtain ⟨P,hP⟩ := hp j
  simp_rw [hP]
  exact differentiable_mvPolynomial_eval P

theorem pairPoly_comp (p : ℂ[X]) (Q : DiscTest) :
    ∃ P : DiscTest, ∀ w, MvPolynomial.eval w P = p.eval (MvPolynomial.eval w Q) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨R,hR⟩ := hq
    exact ⟨P+R,by simp [hP,hR]⟩
  | monomial n c => exact ⟨MvPolynomial.C c * Q^n,by simp [Polynomial.eval_monomial]⟩

theorem PairLift.jump {g : Torus2 → ℂ} (hg : PairLift g)
    {f : ℂ → DiscPoint} (hf : DiscPoly f) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : DiscPoint → DiscPoint, PairPoly Q ∧
      (∀ w, pairFixed w → Q w = 0) ∧ ∀ x, Q (pairPoint x) =
        (g x - g (0,x.2)) • (f (boundaryPoint (fastPair.wave n x)) - f 0) := by
  choose p hp using hf
  filter_upwards [hg] with n hn
  obtain ⟨r,hr,he⟩ := hn
  let U := (MvPolynomial.X 0 : DiscTest)^n * MvPolynomial.X 1^n
  choose v hv using fun j => pairPoly_comp (p j).divX U
  let q := fun j => r * v j
  refine ⟨fun w j => MvPolynomial.eval w (q j),fun j => ⟨q j,fun _ => rfl⟩,?_,?_⟩
  · intro w hw
    funext j
    simp [q,hr w hw]
  · intro x
    have hu : MvPolynomial.eval (pairPoint x) U = boundaryPoint (fastPair.wave n x) := by
      rw [fastPair_wave,fastCircle_wave,fastCircle_wave]
      simp [U,pairPoint]
    funext j
    simp only [q,map_mul,hv,hu,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hp,discPoly_factor,
      he,mul_assoc]

end
end PolydiscLean
