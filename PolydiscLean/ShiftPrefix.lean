import PolydiscLean.AngleControl
open Set
namespace PolydiscLean
noncomputable section

theorem shift_angle_small {u δ : ℝ} (hd : δ ≤ 1/2) (hu : |u| < δ) :
    ‖(u : Circle1)‖ < δ := by
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using (hu.le.trans hd))]
  exact hu

theorem lower_frequency_shift {B K i j k : ℕ} (hb : 1 ≤ B) (hjk : j < k)
    {u δ : ℝ} (hd : δ ≤ 1/2) (hu : |u| < B*δ) :
    ‖pathFreq B K i j • ((u / (pathFreq B K i k : ℝ) : ℝ) : Circle1)‖ < δ := by
  have hpos : 0 < (pathFreq B K i j : ℝ) := by exact_mod_cast path_pos hb K i j
  have hp : 0 < (pathFreq B K i k : ℝ) := by exact_mod_cast path_pos hb K i k
  have hm : (pathFreq B K i j : ℝ) * B ≤ pathFreq B K i k := by
    have h : pathRank K i j + 1 ≤ pathRank K i k :=
      (strictMono_nat_of_lt_succ (path_strict K i)) hjk
    have h' := pow_le_pow_right₀ hb h
    rw [pow_succ] at h'
    unfold pathFreq
    exact_mod_cast h'
  have hd' : 0 < δ := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hu) (Nat.cast_nonneg _)
  rw [← QuotientAddGroup.mk_zsmul,zsmul_eq_mul]
  refine shift_angle_small hd ?_
  rw [← mul_div_assoc,abs_div,abs_of_pos hp,abs_mul,abs_of_pos hpos,div_lt_iff₀ hp]
  exact (mul_lt_mul_of_pos_left hu hpos).trans_le (by
    rw [← mul_assoc,mul_comm δ]
    exact mul_le_mul_of_nonneg_right hm hd'.le)

def pathPrefix (B K i k : ℕ) (z : Torus2) : Torus k :=
  fun j => treePhase (pathFreq B K i j) (pathFreq B K (2^K-1-i) j) z

theorem shift_prefix {B K i k : ℕ} (hb : 1 ≤ B)
    {η R δ : ℝ} {S : Set Torus2} {H : PhaseData} (hc : AngleControl H η R S)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hr : R < (B:ℝ)*(δ/2))
    {b : Torus2} (h : b ∉ S) (z : Torus2) :
    dist (pathPrefix B K i k (z - H.shift (pathFreq B K i k)
      (pathFreq B K (2^K-1-i) k) b.1 b.2)) (pathPrefix B K i k z) < δ := by
  rw [dist_pi_lt_iff hd]
  intro j
  have ha := (hc.2.2.2 b h).2.trans_lt hr
  have hu := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) ha
  have hv := lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) ha
  unfold pathPrefix
  rw [treePhase_sub,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  unfold treePhase
  refine (norm_sub_le _ _).trans_lt ?_
  exact (add_lt_add (lower_frequency_shift (i := i) (K := K) hb j.isLt (by linarith) hu)
    (lower_frequency_shift (i := 2^K-1-i) (K := K) hb j.isLt (by linarith) hv)).trans_eq
    (add_halves δ)

theorem shift_residual {η R : ℝ} {S : Set Torus2} {H : PhaseData}
    (hc : AngleControl H η R S) (hη : η ≤ 1/2) {b : Torus2} (h : b ∉ S) (x : Circle1) :
    dist (x + ((arcRepresentative b.1 * (1-phaseQ H.U H.V b.2) : ℝ) : Circle1)) x ≤ η := by
  have ha := arcRepresentative_mem b.1
  have he : |arcRepresentative b.1 * (1-phaseQ H.U H.V b.2)| ≤ η := by
    rw [abs_mul,abs_of_nonneg ha.1,abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (hc.2.2.2 b h).1
  rw [dist_eq_norm,add_sub_cancel_left,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by simpa using he.trans hη)]
  exact he

end
end PolydiscLean
