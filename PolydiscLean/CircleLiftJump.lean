import PolydiscLean.DiscPoly
open MeasureTheory Filter Set
open scoped Topology Polynomial
namespace PolydiscLean
noncomputable section

theorem discPoly_factor (p : ℂ[X]) (z : ℂ) :
    p.eval z - p.eval 0 = z * p.divX.eval z := by
  have h := congrArg (Polynomial.eval z) (Polynomial.X_mul_divX_add p)
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero] at h
  exact sub_eq_of_eq_add h.symm

theorem fastCircle_wave (n : ℕ) (x : Circle1) :
    boundaryPoint (fastCircle.wave n x) = (boundaryPoint x)^n := by
  rw [← schFourier_nat]
  change boundaryPoint (n • x) = _
  simp [boundaryPoint,fourier_one,fourier_apply]

theorem CircleLift.jump {g : Circle1 → ℂ} (hg : CircleLift g)
    {f : ℂ → DiscPoint} (hf : DiscPoly f) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : ℂ → DiscPoint, DiscPoly Q ∧ Q 0 = 0 ∧
      ∀ x, Q (boundaryPoint x) =
        g x • (f (boundaryPoint (fastCircle.wave n x)) - f 0) := by
  choose p hp using hf
  filter_upwards [hg] with n hn
  obtain ⟨r,hr,he⟩ := hn
  let q := fun j => r * (p j).divX.comp (Polynomial.X^n)
  refine ⟨fun z j => (q j).eval z,fun j => ⟨q j,fun _ => rfl⟩,?_,?_⟩
  · funext j
    simp [q,hr]
  · intro x
    funext j
    simp only [q,Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hp,discPoly_factor,he,fastCircle_wave,mul_assoc]

theorem circleLift_patch {ι : Type} [Fintype ι] {g : ι → Circle1 → ℂ}
    (hg : ∀ i, CircleLift (g i)) {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i))
    {p : ℂ → DiscPoint} (hp : DiscPoly p) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : ℂ → DiscPoint, DiscPoly Q ∧ Q 0 = p 0 ∧
      ∀ x, Q (boundaryPoint x) = p (boundaryPoint x) +
        ∑ i, g i x • (f i (boundaryPoint (fastCircle.wave n x)) - f i 0) := by
  filter_upwards [eventually_all.mpr (fun i => (hg i).jump (hf i))] with n hn
  choose q hq h0 he using hn
  refine ⟨fun z => p z + ∑ i, q i z,hp.add (discPoly_sum _ hq),?_,?_⟩
  · simp [h0]
  · intro x
    simp only [he]

end
end PolydiscLean
