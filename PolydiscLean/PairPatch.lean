import PolydiscLean.PairLiftJump
open MeasureTheory Filter Set Finset
open scoped Topology
namespace PolydiscLean
noncomputable section

variable {ι : Type} [Fintype ι]

theorem pairLift_patch {g : ι → Torus2 → ℂ} (hg : ∀ i, PairLift (g i))
    {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i))
    {p : DiscPoint → DiscPoint} (hp : PairPoly p) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : DiscPoint → DiscPoint, PairPoly Q ∧
      (∀ w, pairFixed w → Q w = p w) ∧ ∀ x, Q (pairPoint x) = p (pairPoint x) +
        ∑ i, (g i x - g i (0,x.2)) • (f i (boundaryPoint (fastPair.wave n x)) - f i 0) := by
  filter_upwards [eventually_all.mpr (fun i => (hg i).jump (hf i))] with n hn
  choose q hq h0 he using hn
  refine ⟨fun z => p z + ∑ i, q i z,?_,?_,fun x => by simp only [he]⟩
  · intro j
    obtain ⟨P,hP⟩ := hp j
    choose Q hQ using fun i => hq i j
    exact ⟨P + ∑ i, Q i,fun z => by simp only [Pi.add_apply,Finset.sum_apply,hP,hQ,map_add,map_sum]⟩
  · intro w hw
    simp [fun i => h0 i w hw]

theorem pairPatch_approx {p : DiscPoint → DiscPoint} (hp : PairPoly p)
    {g : ι → Torus2 → ℂ} (hg : ∀ i, Continuous (g i)) (hz : ∀ i x, g i (0,x) = 0)
    {f : ι → ℂ → DiscPoint} (hf : ∀ i, DiscPoly (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ Q : DiscPoint → DiscPoint, PairPoly Q ∧ (∀ w, pairFixed w → Q w = p w) ∧
      ∀ x, dist (Q (pairPoint x))
        (discPatch (p ∘ pairPoint) g f (x,fastPair.wave n x)) < ε := by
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
  choose v hv he using fun i => pairLift_dense ⟨g i,hg i⟩ (hz i) hδ
  filter_upwards [pairLift_patch (g := v) hv hf hp] with n h
  obtain ⟨Q,hQ,h0,hq⟩ := h
  refine ⟨Q,hQ,h0,fun x => ?_⟩
  rw [hq,discPatch,Function.comp_apply,dist_add_left,dist_eq_norm,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  have hh (i : ι) : ‖(v i x - v i (0,x.2)) • u (i,fastPair.wave n x) - g i x • u (i,fastPair.wave n x)‖ ≤ δ * B := by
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




