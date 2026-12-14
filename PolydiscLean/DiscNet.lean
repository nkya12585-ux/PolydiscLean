import PolydiscLean.DiscSeparation
import PolydiscLean.HpComplete
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

abbrev DiscTest := MvPolynomial (Fin 2) ℂ

def DiscUnit (Q : DiscTest) := polyHardy 2 (fun z => MvPolynomial.eval z Q) ≤ 1
def discSq (Q : DiscTest) (z : DiscPoint) := ‖MvPolynomial.eval z Q‖ ^ 2

theorem discSq_cont (Q : DiscTest) : Continuous (discSq Q) :=
  (mvPoly_eval_continuous Q).norm.pow 2

theorem discNet {R ε : ℝ} (hr : 0 < R) (hr' : R < 1) (he : 0 < ε) :
    ∃ s : Finset DiscTest, (∀ Q ∈ s, DiscUnit Q) ∧ ∀ Q, DiscUnit Q →
      ∃ P ∈ s, ∀ z, ‖z‖ ≤ R → dist (discSq P z) (discSq Q z) < ε := by
  classical
  by_contra! h
  obtain ⟨Q,hQ,hsep⟩ := exists_seq_of_forall_finset_exists DiscUnit
    (fun P Q => ∃ z, ‖z‖ ≤ R ∧ ε ≤ dist (discSq P z) (discSq Q z)) h
  obtain ⟨φ,g,hφ,hg,hl⟩ := polyHardy_arzela_dilation (by norm_num : (0:ℝ) < 2)
    hr.le hr' Q ENNReal.one_ne_top hQ
  have hcmp : IsCompact (closedPolydisc 2) := by
    have heq : closedPolydisc 2 = closedBall (0 : DiscPoint) 1 := by
      ext z
      rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
      rfl
    rw [heq]
    exact isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hcmp.exists_bound_of_continuousOn hg
  have hu := (isCompact_closedBall (0 : ℂ) (C+1)).uniformContinuousOn_of_continuous
    ((continuous_norm.pow 2 : Continuous (fun x : ℂ => ‖x‖^2)).continuousOn)
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu _ (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hl (min δ 1)
    (lt_min hd zero_lt_one))
  obtain ⟨z,hz,hz'⟩ := hsep _ _ (hφ (Nat.lt_succ_self N))
  let w := (R : ℂ)⁻¹ • z
  have hw : w ∈ closedPolydisc 2 := by
    change ∀ j, ‖(R : ℂ)⁻¹ * z j‖ ≤ 1
    intro j
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,inv_mul_le_iff₀ hr,
      mul_one]
    exact (norm_le_pi_norm z j).trans hz
  have hw' : (R : ℂ) • w = z := smul_inv_smul₀ (by exact_mod_cast hr.ne') _
  have hh (n) (hn : N ≤ n) : dist (‖g w‖^2) (discSq (Q (φ n)) z) < ε/2 := by
    have hh := hN n hn w hw
    rw [hw',lt_min_iff] at hh
    refine hδ _ (mem_closedBall_zero_iff.mpr (by linarith [hC w hw])) _
      (mem_closedBall_zero_iff.mpr ?_) hh.1
    have ht := abs_norm_sub_norm_le (g w) (MvPolynomial.eval z (Q (φ n)))
    rw [← dist_eq_norm] at ht
    linarith [(abs_le.mp ht).1,hh.2,hC w hw]
  exact hz'.not_gt (lt_of_le_of_lt (dist_triangle _ (‖g w‖^2) _)
    (by rw [dist_comm _ (‖g w‖^2)]
        linarith [hh N le_rfl,hh (N+1) (Nat.le_succ _)]))

end
end PolydiscLean
