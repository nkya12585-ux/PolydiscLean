import PolydiscLean.DiscEnv
open MeasureTheory Set Metric
namespace PolydiscLean
noncomputable section

theorem discTrial_shift {R ρ δ : ℝ} (hr : ρ < R) (hr' : 0 < R) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b : DiscPoint, ‖a‖ ≤ ρ → dist a b < η →
      ∀ p, DiscTrial R a p → ∃ q, DiscTrial R b q ∧
        ∀ x, dist (p (boundaryPoint x)) (q (boundaryPoint x)) < δ := by
  let t := min 1 (δ / (4*R))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (4*R) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨min (t*(R-ρ)) (δ/2),lt_min (mul_pos ht (sub_pos.mpr hr)) (half_pos hd),?_⟩
  intro a b ha hab p hp
  rw [dist_comm,dist_eq_norm,lt_min_iff] at hab
  let q := fun z => b + ((1-t : ℝ) : ℂ) • (p z - p 0)
  have eq (z) : q z = (1-t) • p z + t • a + (b-a) := by
    simp only [q,hp.2.1,Complex.coe_smul,smul_sub,sub_smul,one_smul]
    abel
  refine ⟨q,⟨hp.1.recenter _ _,by simp [q],?_⟩,?_⟩
  · intro x
    rw [eq]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    refine lt_of_le_of_lt (add_le_add (norm_add_le _ _) le_rfl) ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1),abs_of_pos ht]
    nlinarith [hp.2.2 x,hab.1]
  · intro x
    rw [eq,dist_comm,dist_eq_norm]
    have he (v : DiscPoint) : (1-t) • v + t • a + (b-a) - v = t • (a-v) + (b-a) := by
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [he]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    have hb := (norm_sub_le a (p (boundaryPoint x))).trans (add_le_add (ha.trans hr.le)
      (hp.2.2 x).le)
    nlinarith [hab.2]

end
end PolydiscLean
