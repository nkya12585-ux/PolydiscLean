import PolydiscLean.DiscEnvProcess
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def discMixWeight (t : ℝ) (n : ℕ) (x : Circle1) :=
  min 1 ((n:ℝ) * max 0 (t/2 - dist x ((0:ℝ) : Circle1)))

theorem discMixWeight_cont (t n) : Continuous (discMixWeight t n) := by
  unfold discMixWeight
  fun_prop

theorem discMixWeight_event (t : ℝ) (ht : t ≤ 1) (x : Circle1) :
    ∀ᶠ n in atTop, discMixWeight t n x = (circleArc 0 t).indicator (fun _ => (1:ℝ)) x := by
  rw [circleArc_ball 0 ht]
  by_cases hx : x ∈ ball ((0:ℝ) : Circle1) (t/2)
  · rw [indicator_of_mem hx]
    have hp := sub_pos.mpr (mem_ball.mp hx)
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / (t/2 - dist x ((0:ℝ) : Circle1)))
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold discMixWeight
    rw [max_eq_right hp.le]
    exact min_eq_left ((div_lt_iff₀ hp).mp (hN.trans_le (by exact_mod_cast hn))).le
  · rw [indicator_of_notMem hx]
    have hh := sub_nonpos.mpr (le_of_not_gt (mt mem_ball.mpr hx))
    exact Eventually.of_forall fun n => by
      rw [discMixWeight,max_eq_left hh,mul_zero,min_eq_right zero_le_one]

def discMix (p q : ℂ → DiscPoint) (t : ℝ) (n : ℕ) (z : Torus2) :=
  discMixWeight t n z.1 • p (boundaryPoint z.2) +
    (1-discMixWeight t n z.1) • q (boundaryPoint z.2)

variable {R : ℝ} {a : DiscPoint} {p q : ℂ → DiscPoint}
theorem discMix_cont (hp : DiscPoly p) (hq : DiscPoly q) (t n) :
    Continuous (discMix p q t n) :=
  let h := (discMixWeight_cont t n).comp (continuous_fst (Y := Circle1))
  let h' := continuous_boundaryPoint.comp (continuous_snd (X := Circle1))
  (h.smul (hp.diff.continuous.comp h')).add
    ((continuous_const.sub h).smul (hq.diff.continuous.comp h'))

theorem discMix_lt (hp : DiscTrial R a p) (hq : DiscTrial R a q) (t n z) :
    ‖discMix p q t n z‖ < R := by
  have hb : 0 ≤ discMixWeight t n z.1 :=
    le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _))
  exact mem_ball_zero_iff.mp ((convex_ball (0 : DiscPoint) R)
    (mem_ball_zero_iff.mpr (hp.2.2 z.2)) (mem_ball_zero_iff.mpr (hq.2.2 z.2))
    hb (sub_nonneg.mpr (min_le_left _ _)) (by ring))

end
end PolydiscLean

