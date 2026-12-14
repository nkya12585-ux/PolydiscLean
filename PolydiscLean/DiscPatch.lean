import PolydiscLean.CircleLiftJump
open MeasureTheory Filter Set Finset
open scoped Topology
namespace PolydiscLean
noncomputable section

variable {X ι : Type} [TopologicalSpace X] [Fintype ι]

def discPatch (p : X → DiscPoint) (g : ι → X → ℂ) (f : ι → ℂ → DiscPoint)
    (z : X × Circle1) :=
  p z.1 + ∑ i, g i z.1 • (f i (boundaryPoint z.2) - f i 0)

theorem discPatch_cont {p : X → DiscPoint} (hp : Continuous p)
    {g : ι → X → ℂ} (hg : ∀ i, Continuous (g i))
    {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i)) :
    Continuous (discPatch p g f) :=
  (hp.comp continuous_fst).add (continuous_finsetSum _ fun i _ =>
    ((hg i).comp continuous_fst).smul (((hf i).diff.continuous.comp
      (continuous_boundaryPoint.comp continuous_snd)).sub continuous_const))

theorem discPatch_approx {p : ℂ → DiscPoint} (hp : DiscPoly p)
    {g : ι → Circle1 → ℂ} (hg : ∀ i, Continuous (g i))
    {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : ℂ → DiscPoint, DiscPoly Q ∧ Q 0 = p 0 ∧
      ∀ x, dist (Q (boundaryPoint x))
        (discPatch (p ∘ boundaryPoint) g f (x,fastCircle.wave n x)) < ε := by
  classical
  letI : TopologicalSpace ι := ⊥
  letI : DiscreteTopology ι := ⟨rfl⟩
  let u := fun z : ι × Circle1 => f z.1 (boundaryPoint z.2) - f z.1 0
  have hc : Continuous u := by
    rw [continuous_prod_of_discrete_left]
    intro i
    change Continuous (fun x => f i (boundaryPoint x) - f i 0)
    exact ((hf i).diff.continuous.comp continuous_boundaryPoint).sub (continuous_const (y := f i 0))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let B := |C| + 1
  let N : ℝ := Fintype.card ι
  have hn : 0 ≤ N := by unfold N; positivity
  have hb : 0 < B := by unfold B; positivity
  let δ := ε/(N+1)/B
  have hδ : 0 < δ := by unfold δ; positivity
  choose v hv he using fun i => circleLift_dense ⟨g i,hg i⟩ hδ
  filter_upwards [circleLift_patch (g := fun i => ⇑(v i)) hv hf hp] with n h
  obtain ⟨Q,hQ,h0,hq⟩ := h
  refine ⟨Q,hQ,h0,fun x => ?_⟩
  rw [hq,discPatch,Function.comp_apply,dist_add_left,dist_eq_norm,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  have hh (i : ι) : ‖v i x • u (i,fastCircle.wave n x) - g i x • u (i,fastCircle.wave n x)‖ ≤ δ * B := by
    rw [← sub_smul,norm_smul,norm_sub_rev]
    exact mul_le_mul (he i x).le ((hC _ (mem_univ _)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) hδ.le
  refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans_lt ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show δ * B = ε/(N+1) by unfold δ; field_simp]
  change N * _ < _
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith

end
end PolydiscLean

