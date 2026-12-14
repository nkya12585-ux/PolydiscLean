import PolydiscLean.PartialWeight
open MeasureTheory Set Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

theorem phase_product_error {a b c d C ε : ℝ}
    (hb : |b| ≤ 2) (hc : |c| ≤ C) (ha : |a-c| ≤ ε) (hd : |b-d| ≤ ε) :
    |a*b-c*d| ≤ (2+C)*ε := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul,mul_comm 2]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc))

namespace PhaseProfile
variable (P : PhaseProfile)

def stepOp (H : PhaseData) (B K i k : ℕ) :=
  H.transport P (pathFreq B K i k) (pathFreq B K (2^K-1-i) k)

set_option maxHeartbeats 1200000 in
theorem step_error (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ (H : PhaseData) (R : ℝ) (S : Set Torus2), AngleControl H η R S →
    ∀ᶠ B : ℕ in atTop, ∀ K i : ℕ, ∀ z : Torus2,
      |P.stepOp H B K i k (P.partialWeight B K i k) z - P.partialWeight B K i (k+1) z| ≤ ε := by
  let C := (2:ℝ)^k
  let τ := ε / (2*(2+C))
  have hc : 0 < C := by unfold C; positivity
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous P.cont) τ ht
  obtain ⟨δ,hδ,hp⟩ := P.partialWeight_uniform k ht
  let D := min δ 1
  have hd' : 0 < D := lt_min hδ zero_lt_one
  filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show 0 < ε/(16*C) by positivity)).filter_mono nhdsWithin_le_nhds]
    with η hη hη' hη''
  intro H R S h
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (R/(D/2)))]
    with B hb hB
  intro K i z
  let M := pathFreq B K i k
  let N := pathFreq B K (2^K-1-i) k
  let g := P.partialWeight B K i k
  let c := P.partialWeight B K i (k+1) z
  let T := H.transportTerm P M N g z
  have hi : Integrable T haar2 := H.term_integrable P (path_pos hb _ _ _) (path_pos hb _ _ _)
    (P.partialWeight_cont _ _ _ _) _
  change |(∫ b, T b ∂haar2) - c| ≤ ε
  have heq : (∫ b, T b - c ∂haar2) = (∫ b, T b ∂haar2) - c := by
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [← heq]
  refine le_trans (avg_bad_bound (a := (2+C)*τ) (b := 4*C) (by positivity) (by positivity)
    h.2.1 (hi.sub (integrable_const c)) ?_ ?_) ?_
  · intro b
    refine (abs_sub _ _).trans ?_
    have hT : |T b| ≤ C*2 := by
      unfold T PhaseData.transportTerm
      rw [abs_mul,abs_of_nonneg (P.bounds _).1]
      exact mul_le_mul (P.partialWeight_bound _ _ _ _ _) (P.bounds _).2 (P.bounds _).1 hc.le
    have hC : |c| ≤ C*2 := by
      unfold C
      rw [← pow_succ]
      exact P.partialWeight_bound _ _ _ _ _
    linarith
  · intro b hgood
    have hr := (div_lt_iff₀ (half_pos hd')).mp hB
    have hx := shift_prefix (K := K) (i := i) (k := k) hb h hd' (min_le_right _ _) hr hgood z
    have hy := hf ((shift_residual h hη'.le hgood (treePhase M N z)).trans_lt hη)
    rw [Real.dist_eq] at hy
    have hc' : c = g z * P.F (treePhase M N z) := Finset.prod_range_succ _ _
    rw [hc']
    unfold T PhaseData.transportTerm
    exact phase_product_error (by rw [abs_of_nonneg (P.bounds _).1]; exact (P.bounds _).2)
      (P.partialWeight_bound _ _ _ _ _) (hp _ _ _ _ _ (hx.trans_le (min_le_left _ _))).le hy.le
  · have hh : (2+C)*τ = ε/2 := by unfold τ; field_simp
    rw [hh]
    have hq := (lt_div_iff₀ (by positivity : 0 < 16*C)).mp hη''
    nlinarith [mul_le_mul_of_nonneg_right h.2.2.1 hc.le]

end PhaseProfile
end
end PolydiscLean
