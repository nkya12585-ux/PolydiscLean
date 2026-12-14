import PolydiscLean.FastAverage
open MeasureTheory Filter Set AddCircle
open scoped Topology Polynomial
namespace PolydiscLean
noncomputable section

def CircleLift (g : Circle1 → ℂ) :=
  ∀ᶠ n : ℕ in atTop, ∃ p : ℂ[X], p.eval 0 = 0 ∧
    ∀ x, p.eval (boundaryPoint x) = g x * boundaryPoint (fastCircle.wave n x)

theorem circleLift_fourier (k : ℤ) : CircleLift (fourier k) := by
  filter_upwards [eventually_gt_atTop k.natAbs] with n hn
  have hp : 0 < k+(n:ℤ) := by omega
  let j := (k+(n:ℤ)).toNat
  have hj : 0 < j := by unfold j; omega
  refine ⟨Polynomial.X^j,by simp [hj.ne'],?_⟩
  intro x
  have he : boundaryPoint (fastCircle.wave n x) = fourier (n:ℤ) x := by
    change boundaryPoint (n • x) = _
    simp [boundaryPoint,fourier_one,fourier_apply]
  rw [Polynomial.eval_pow,Polynomial.eval_X,← schFourier_nat,he,← fourier_add,
    show (j:ℤ) = k+n by unfold j; omega]

theorem circleLift_span {g : C(Circle1,ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (@fourier (1:ℝ)))) : CircleLift g := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact circleLift_fourier k
  | zero => exact Eventually.of_forall fun n => ⟨0,by simp,by simp⟩
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with n hn hm
    obtain ⟨p,hp,he⟩ := hn
    obtain ⟨q,hq,hd⟩ := hm
    exact ⟨p+q,by simp [hp,hq],fun x => by simp [he,hd,add_mul]⟩
  | smul c f _ hf =>
    filter_upwards [hf] with n hn
    obtain ⟨p,hp,he⟩ := hn
    exact ⟨Polynomial.C c*p,by simp [hp],fun x => by simp [he,mul_assoc]⟩

theorem circleLift_dense (f : C(Circle1,ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Circle1,ℂ), CircleLift g ∧ ∀ x, ‖f x - g x‖ < ε := by
  have hh : f ∈ (Submodule.span ℂ (range (@fourier (1:ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh ε hε
  exact ⟨g,circleLift_span hg,fun x => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist x).trans_lt hd⟩

end
end PolydiscLean
