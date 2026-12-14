import PolydiscLean.SchDelete
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schSum_cover {α β : Type} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (e : β → α)
    (h : ∀ i, f i ≠ 0 → ∃ j, e j = i ∧ f i ≤ g j) :
    ∑' i, f i ≤ ∑' j, g j := by
  classical
  let F := fun i j => if i = e j then g j else 0
  have hi (i) : f i ≤ ∑' j, F i j := by
    by_cases hh : f i = 0
    · simp [hh]
    obtain ⟨j,hj,hg⟩ := h i hh
    exact hg.trans (by simpa only [F,hj,if_true] using ENNReal.le_tsum (f := F i) j)
  refine (ENNReal.tsum_le_tsum hi).trans_eq ?_
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun j => by simp [F]

theorem schDelete_sum (d : ℕ) {ρ q : ℝ} (hρ : ρ < 1) (hq : 0 < q) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ (μ : Measure (Fin (d+1) → ℂ)),
    (∀ᵐ w ∂μ, ∃ j, ‖w j‖ ≤ ρ) → ∀ B : ℝ≥0∞,
    (∀ j, schWindowSum (μ.map (faceDelete j)) q ≤ B) → schWindowSum μ q ≤ K * B := by
  classical
  let A := {i : DyadicIndex | (1-ρ)/2 < scaleWidth i.1}
  haveI : Fintype A := (finite_dyadic_long (show 0 < (1-ρ)/2 by linarith)).fintype
  let J := Fin (d+1) × ↥A
  let C := (ENNReal.ofReal (1-ρ))⁻¹ ^ q
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne')
  refine ⟨Fintype.card J * C,by finiteness,?_⟩
  intro μ hf B hB
  let e := fun u : J × SchIndex d => u.1.1.insertNth (α := fun _ => DyadicIndex) u.1.2.val u.2
  let g := fun u : J × SchIndex d =>
    C * schRatio (μ.map (faceDelete u.1.1)) u.2 ^ q
  refine (schSum_cover (fun R => schRatio μ R ^ q) g e ?_).trans ?_
  · intro R hr
    obtain ⟨j,hj⟩ := schDelete_exists μ hf R (fun h => hr (by rw [h,ENNReal.zero_rpow_of_pos hq]))
    have ha : R j ∈ A := show (1-ρ)/2 < scaleWidth (R j).1 by linarith
    refine ⟨((j,⟨R j,ha⟩),j.removeNth R),?_,?_⟩
    · simp [e]
    · have hh := ENNReal.rpow_le_rpow (schDelete_ratio μ R j hρ hj) hq.le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hh
  · rw [show (∑' j, g j) = ∑' i : J, ∑' R, g (i,R) from ENNReal.tsum_prod (f := fun i R => g (i,R)),tsum_fintype,mul_assoc]
    have hu (j : J) : ∑' R, g (j,R) ≤ C * B := by
      unfold g
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (hB j.1)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)

end
end PolydiscLean



