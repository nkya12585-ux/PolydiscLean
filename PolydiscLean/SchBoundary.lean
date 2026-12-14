import PolydiscLean.SchCells
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schFace (j : Fin d) := {w ∈ closedPolydisc d | ‖w j‖ = 1}

theorem schStrip_average (μ : Measure (Fin d → ℂ)) (j : Fin d) (n : ℕ) :
    ∃ k : Fin (2^n), μ (schFace j) ≤ schRatio μ (schStrip j n k) := by
  classical
  have h0 : 0 < (2:ℕ)^n := by positivity
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun l => μ (schBox (schStrip j n l))) ⟨⟨0,h0⟩,Finset.mem_univ _⟩
  refine ⟨k,?_⟩
  refine le_trans ((measure_mono (schStrip_cover j n)).trans (measure_iUnion_le _)) ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun l hl => hk l hl)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,schRatio,
    schStrip_volume,scaleWidth, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),div_eq_mul_inv,ENNReal.inv_pow,inv_inv]
  push_cast
  rw [mul_comm]
  norm_num

theorem schFace_zero (μ : Measure (Fin d → ℂ)) {q : ℝ} (hq : 0 < q)
    (hs : (∑' R, schRatio μ R ^ q) ≠ ∞) (j : Fin d) : μ (schFace j) = 0 := by
  choose k hk using schStrip_average μ j
  let R := fun n => schStrip j n (k n)
  have hi : Function.Injective R := by
    intro a b he
    have h := congrArg (fun r : SchIndex d => (r j).1) he
    simpa [R,schStrip] using h
  by_contra hn
  have h : (∑' _ : ℕ, μ (schFace j) ^ q) ≤ ∑' r, schRatio μ r ^ q :=
    (ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow (hk n) hq.le).trans
      (tsum_comp_le_tsum_of_injective hi (fun r => schRatio μ r ^ q))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simp [ENNReal.rpow_eq_zero_iff,hn,hq.not_gt])] at h
  exact hs (top_unique h)

theorem sch_open_support (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {q : ℝ} (hq : 0 < q) (hs : (∑' R, schRatio μ R ^ q) ≠ ∞) :
    ∀ᵐ w ∂μ, w ∈ polydisc d := by
  have h (j : Fin d) : ∀ᵐ w ∂μ, w ∉ schFace j := by
    simpa [ae_iff] using schFace_zero μ hq hs j
  filter_upwards [hμ,ae_all_iff.mpr h] with w hw hh
  exact fun j => lt_of_le_of_ne (hw j) fun he => hh j ⟨hw,he⟩

end
end PolydiscLean


