import PolydiscLean.PathMass
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

theorem path_distance {B K j : ℕ} (hb : 1 ≤ B) (hj : j < K)
    (i : ℕ) (u v : Circle1) :
    ‖pathFreq B K i j • (u-v)‖ ≤ (freq B K 0 i : ℝ) * dist u v := by
  have hm : Monotone (pathRank K i) := (strictMono_nat_of_lt_succ (path_strict K i)).monotone
  have h : pathRank K i j ≤ preorder K 0 i := by
    have he : pathRank K i (K-1) = preorder K 0 i := by
      simp [pathRank,show K-1+1=K by omega]
    exact (hm (show j ≤ K-1 by omega)).trans_eq he
  refine (norm_zsmul_le _ _).trans ?_
  rw [pathFreq,Int.norm_natCast,dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast pow_le_pow_right₀ hb h) (norm_nonneg _)

def pathPhases (B K i : ℕ) (z : Torus2) : Torus K :=
  fun j => treePhase (pathFreq B K i j) (pathFreq B K (2^K-1-i) j) z

theorem pathPhases_close {B K : ℕ} (hb : 1 ≤ B) (i : ℕ) {z w : Torus2} {t δ : ℝ}
    (hd : 0 < δ) (ht : 2*t < δ)
    (hx : dist w.1 z.1 < 1 - treeRadius t (freq B K 0 i))
    (hy : dist w.2 z.2 < 1 - treeRadius t (revFreq B K 0 i)) :
    dist (pathPhases B K i w) (pathPhases B K i z) < δ := by
  have hm : 0 < freq B K 0 i := pow_pos (by omega) _
  have hn : 0 < revFreq B K 0 i := pow_pos (by omega) _
  rw [dist_pi_lt_iff hd]
  intro j
  unfold pathPhases treePhase
  rw [dist_eq_norm,sub_sub_sub_comm,← smul_sub,← smul_sub]
  refine (norm_sub_le _ _).trans_lt (lt_of_le_of_lt ?_ ht)
  rw [two_mul]
  exact add_le_add ((path_distance hb j.isLt i w.1 z.1).trans
    ((mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)).trans (treeRadius_depth hm)))
    ((path_distance hb j.isLt (2^K-1-i) w.2 z.2).trans
    ((mul_le_mul_of_nonneg_left hy.le (Nat.cast_nonneg _)).trans (treeRadius_depth hn)))

namespace PhaseProfile
variable (P : PhaseProfile)

def pathFactor (K : ℕ) (x : Torus K) := (∏ j, P.F (x j)) / (2:ℝ)^K

theorem pathFactor_eq (B K i : ℕ) (z : Torus2) :
    P.pathFactor K (pathPhases B K i z) = ‖weight B K i P.c z‖ / 2^K := by
  rw [P.path_product,← Fin.prod_univ_eq_prod_range]
  rfl

theorem window_margin (K : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1/4 ∧ ∀ B : ℕ, 1 ≤ B → ∀ i < 2^K, ∀ z ∈ P.goodPath B K i,
      ∀ w : Torus2, dist w.1 z.1 < 1 - treeRadius t (freq B K 0 i) →
      dist w.2 z.2 < 1 - treeRadius t (revFreq B K 0 i) → w ∈ P.omegaSet B K := by
  have hc : Continuous (P.pathFactor K) :=
    (continuous_finsetProd _ fun j _ => P.cont.comp (continuous_apply j)).div_const _
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (1/4) (by norm_num)
  let t := min (δ/4) (1/8)
  have ht : 2*t < δ := by unfold t; linarith [min_le_left (δ/4) (1/8)]
  refine ⟨t,by unfold t; positivity,by unfold t; linarith [min_le_right (δ/4) (1/8)],?_⟩
  intro B hb i hi z hz w hx hy
  have he := h (pathPhases_close (K := K) hb i hδ ht hx hy)
  rw [P.pathFactor_eq,P.pathFactor_eq,Real.dist_eq] at he
  change (1:ℝ)/2 ≤ ‖weight B K i P.c z‖ / 2^K at hz
  change 1/4 < P.event B K w
  linarith [(abs_lt.mp he).1,P.path_le_event B hi w]

end PhaseProfile
end
end PolydiscLean
