import PolydiscLean.GlueStripLimit
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section
namespace GlueRun
variable (G : GlueRun)

def law := haar2.map G.W

instance : IsProbabilityMeasure G.law := ⟨by rw [law,Measure.map_apply G.measurable MeasurableSet.univ]; simp⟩

theorem support : ∀ᵐ w ∂G.law, w ∈ polydisc 2 := by
  refine (ae_map_iff G.measurable.aemeasurable (isOpen_polydisc 2).measurableSet).mpr ?_
  exact Eventually.of_forall fun x => (pi_norm_lt_iff zero_lt_one).mp (G.inside x)

theorem collar_subset (n : ℕ) : G.W ⁻¹' polydiscCollar 2 (G.step n).R ⊆
    ⋃ k : ℕ, (G.step (k+n+1)).J := by
  rintro x ⟨j,hj⟩
  by_contra hn
  have hq : G.Quiet n x := by
    intro m hm hx
    exact hn (mem_iUnion.mpr ⟨m-n-1,by rwa [show m-n-1+n+1 = m by omega]⟩)
  exact hj.not_ge ((norm_le_pi_norm (G.W x) j).trans ((G.step n).safe x _ (G.close hq)).1)

def stripCost (k : ℕ) := ENNReal.ofReal ((1/2:ℝ)^k * (insertBound+1))

theorem stripCost_sum : ∑' k, stripCost k ≠ ∞ := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
    (insertBound+1)
  have hp := insertBound_pos
  unfold stripCost
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h]
  exact ENNReal.ofReal_ne_top

theorem collar_bound (n : ℕ) :
    polynomialCollarPower G.law 2 (G.step n).R ≤ ∑' k, stripCost (k+n) := by
  refine iSup_le fun Q => ?_
  unfold law
  rw [setLIntegral_map (measurableSet_polydiscCollar _ _)
    ((mvPoly_eval_continuous Q.val).measurable.enorm.pow_const _) G.measurable]
  refine (lintegral_mono_set (G.collar_subset n)).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine ENNReal.tsum_le_tsum fun k => (G.strip_lintegral (k+n) (Q := Q.val) Q.property).trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((G.width_anti (Nat.le_succ _)).trans (G.width_bound _)) (by linarith [insertBound_pos]))

theorem collar_zero : collarPolynomialLimit G.law 2 = 0 := by
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto (ENNReal.tendsto_sum_nat_add _ stripCost_sum) (Eventually.of_forall fun n => ?_)
  obtain ⟨k,hk⟩ := (radii_tendsto.eventually (Ioi_mem_nhds (G.step n).rad)).exists
  exact (iInf_le (fun i => polynomialCollarPower G.law 2 (radii i).val) k).trans
    ((polynomialCollarPower_antitone G.law 2 (le_of_lt hk)).trans (G.collar_bound n))

end GlueRun
end
end PolydiscLean

