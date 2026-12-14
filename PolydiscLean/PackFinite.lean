import PolydiscLean.PackBase
open MeasureTheory Set Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem pack_cancel {a q : ℝ} (ha : 1 < a) (hq : a.HolderConjugate q)
    {S C : ℝ≥0∞} (hf : S ≠ ∞) (h : S ≤ C * S^q⁻¹) : S ≤ C^a := by
  by_cases hz : S = 0
  · simp [hz]
  have hp := zero_lt_one.trans ha
  have hl : S^a⁻¹ ≤ C := by
    apply (ENNReal.mul_le_mul_iff_left (show S^q⁻¹ ≠ 0 from (ENNReal.rpow_pos (pos_of_ne_zero hz) hf).ne')
      (ENNReal.rpow_ne_top_of_ne_zero hz hf)).mp
    rwa [← ENNReal.rpow_add _ _ hz hf,hq.inv_add_inv_eq_one,ENNReal.rpow_one]
  have hu := ENNReal.rpow_le_rpow hl hp.le
  rwa [← ENNReal.rpow_mul,inv_mul_cancel₀ hp.ne',ENNReal.rpow_one] at hu

theorem pack_finite {d : ℕ} {a q : ℝ} (ha : 1 < a) (hq : a.HolderConjugate q)
    {Ω : Set (Torus d)} (hΩ : MeasurableSet Ω) (s : Finset (SchIndex d))
    (hs : ∀ i ∈ s, packBase i ⊆ Ω) :
    ∑ i ∈ s, ENNReal.ofReal (schVolume i)^a ≤
      (packCost d * packBound d q * torusMeasure d Ω)^a := by
  classical
  let V := fun i : SchIndex d => ENNReal.ofReal (schVolume i)
  let w := fun i => if i ∈ s then V i ^ (a-1) else 0
  have hp := hq.symm.pos
  have he : ∑' i, w i ^ q = ∑ i ∈ s, V i ^ a := by
    rw [tsum_eq_sum (s := s) (fun i hi => by simp [w,hi,ENNReal.zero_rpow_of_pos hp])]
    refine sum_congr rfl fun i hi => ?_
    rw [show w i = V i ^ (a-1) from if_pos hi,← ENNReal.rpow_mul,show (a-1)*q = a by
      rw [← hq.div_conj_eq_sub_one,div_mul_cancel₀ _ hp.ne']]
  have hf : ∑ i ∈ s, V i ^ a ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ =>
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have h := packOpen w hq.symm.lt.le (by rwa [he]) hΩ (by
    intro R hr
    have hm : R ∈ s := by by_contra hn; simp [w,hn] at hr
    exact openTent_cell hΩ (packCenter_cell R) (packCenter_tent (hs R hm)))
  rw [he,mul_right_comm] at h
  refine pack_cancel ha hq hf (le_trans ?_ h)
  refine le_trans ?_ (ENNReal.sum_le_tsum s)
  refine sum_le_sum fun i hi => ?_
  change V i ^ a ≤ V i * w i
  rw [show w i = V i ^ (a-1) from if_pos hi]
  have hu := ENNReal.rpow_add_of_nonneg (x := V i) 1 (a-1) zero_le_one (by linarith)
  rw [show 1+(a-1) = a by ring,ENNReal.rpow_one] at hu
  exact hu.le
end
end PolydiscLean
