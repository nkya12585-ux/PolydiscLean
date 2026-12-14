import PolydiscLean.PairLift
open MeasureTheory Set Filter AddCircle UnitAddTorus
open scoped Topology
namespace PolydiscLean
noncomputable section

def pairCoord (x : Torus2) : UnitAddTorus (Fin 2) := ![x.1,x.2]

theorem pairCoord_cont : Continuous pairCoord := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact continuous_fst
  · exact continuous_snd

theorem pairLift_span {g : C(UnitAddTorus (Fin 2),ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourier (d := Fin 2)))) :
    PairLift (g ∘ pairCoord) := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    have he : mFourier k ∘ pairCoord =
        fun x => fourier (k 0) x.1 * fourier (k 1) x.2 := by
      funext x
      change (∏ j, fourier (k j) (pairCoord x j)) = _
      rw [Fin.prod_univ_two]
      rfl
    rw [he]
    exact pairLift_char _ _
  | zero => exact Eventually.of_forall fun n => ⟨0,by simp,by simp⟩
  | add f g _ _ hf hg =>
    filter_upwards [hf,hg] with n hn hm
    obtain ⟨p,hp,he⟩ := hn
    obtain ⟨q,hq,hd⟩ := hm
    refine ⟨p+q,fun w hw => by simp [hp w hw,hq w hw],fun x => ?_⟩
    simp [he,hd]
    ring
  | smul c f _ hf =>
    filter_upwards [hf] with n hn
    obtain ⟨p,hp,he⟩ := hn
    refine ⟨MvPolynomial.C c*p,fun w hw => by simp [hp w hw],fun x => ?_⟩
    simp [he]
    ring

theorem pairLift_dense (f : C(Torus2,ℂ)) (h0 : ∀ x, f (0,x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Torus2 → ℂ, PairLift g ∧ ∀ x, ‖f x - (g x - g (0,x.2))‖ < ε := by
  let F : C(UnitAddTorus (Fin 2),ℂ) :=
    ⟨fun x => f (x 0,x 1),f.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have hh : F ∈ (Submodule.span ℂ (range (mFourier (d := Fin 2)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh _ (half_pos hε)
  refine ⟨_,pairLift_span hg,fun x => ?_⟩
  have h (u) : ‖f u - (g ∘ pairCoord) u‖ < ε/2 := by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist (pairCoord u)).trans_lt hd
  have hx := h (0,x.2)
  rw [h0,zero_sub,norm_neg] at hx
  rw [show f x - ((g ∘ pairCoord) x - (g ∘ pairCoord) (0,x.2)) =
    f x - (g ∘ pairCoord) x + (g ∘ pairCoord) (0,x.2) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith [h x])

end
end PolydiscLean
