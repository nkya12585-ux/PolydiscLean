import PolydiscLean.DiscEnvLocal
open Set Finset Metric
namespace PolydiscLean
noncomputable section

theorem discPatch_bumps {X ι : Type} [MetricSpace X] [CompactSpace X] [Fintype ι]
    {K U : ι → Set X} (hk : ∀ i, IsCompact (K i))
    (hu : ∀ i, IsOpen (U i)) (hs : ∀ i, K i ⊆ U i)
    (hd : Pairwise (fun i j => Disjoint (K i) (K j)))
    {p : X → DiscPoint} {R : ℝ} (hr : ∀ x, ‖p x‖ < R) {f : ι → ℂ → DiscPoint}
    (hf : ∀ i, ∀ x ∈ U i, ∀ y : Circle1, ‖p x + (f i (boundaryPoint y) - f i 0)‖ < R) :
    ∃ g : ι → X → ℂ, (∀ i, Continuous (g i)) ∧
      (∀ z, ‖discPatch p g f z‖ < R) ∧
      (∀ i, ∀ x ∈ K i, ∀ y, discPatch p g f (x,y) = p x + (f i (boundaryPoint y) - f i 0)) ∧
      ∀ x ∉ ⋃ i, U i, ∀ y, discPatch p g f (x,y) = p x := by
  classical
  obtain ⟨w,hc,hb,h1,h0,hd'⟩ := discBumps K U hk hu hs hd
  let g := fun i x => (w i x : ℂ)
  have eq (x y i) (hi : w i x ≠ 0) :
      discPatch p g f (x,y) = p x + w i x • (f i (boundaryPoint y) - f i 0) := by
    unfold discPatch
    rw [sum_eq_single i]
    · simp [g,Complex.coe_smul]
    · intro j _ hj
      have hz : w j x = 0 := Classical.byContradiction fun hn => hj (hd' x j i hn hi)
      simp [g,hz]
    · simp
  have ez (x y) (hz : ∀ i, w i x = 0) : discPatch p g f (x,y) = p x := by
    simp [discPatch,g,hz]
  refine ⟨g,fun i => Complex.continuous_ofReal.comp (hc i),?_,?_,?_⟩
  · rintro ⟨x,y⟩
    by_cases hx : ∀ i, w i x = 0
    · rw [ez x y hx]; exact hr x
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    rw [eq x y i hi]
    have h := (convex_ball (0 : DiscPoint) R)
      (mem_ball_zero_iff.mpr (hr x)) (mem_ball_zero_iff.mpr (hf i x (h0 i x hi) y))
      (sub_nonneg.mpr (hb i x).2) (hb i x).1 (sub_add_cancel _ _)
    rw [sub_smul,one_smul,smul_add,← add_assoc,sub_add_cancel] at h
    exact mem_ball_zero_iff.mp h
  · intro i x hx y
    rw [eq x y i (by rw [h1 i x hx]; norm_num),h1 i x hx,one_smul]
  · exact fun x hx y => ez x y fun i => Classical.byContradiction fun hn => hx (mem_iUnion.mpr ⟨i,h0 i x hn⟩)

end
end PolydiscLean
