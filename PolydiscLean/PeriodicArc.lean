import PolydiscLean.CircleAverageMax
open MeasureTheory Set Metric
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem periodic_arc (f : Circle1 → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hi : ∫ z, f z ∂haar1 = 1) {M : ℕ} (hm : 0 < M)
    (hp : Function.Periodic (fun u : ℝ => f (u : Circle1)) (1/M))
    (a x : ℝ) (hx : x ≤ 1) (hw : 1 ≤ x*M) :
    ∫ z in expandedArc a x 1, f z ∂haar1 ≤ 2*x := by
  have hv : (volume : Measure Circle1) = haar1 := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle :
      (volume : Measure Circle1) = ENNReal.ofReal 1 • haar1)
  let g : ℝ → ℝ := fun u => f (u : Circle1)
  have hg : Continuous g := hf.comp (by fun_prop : Continuous ((↑) : ℝ → Circle1))
  let l := a-x/2
  have per (n : ℕ) : (∫ u in l..l+n*(1/(M:ℝ)), g u) =
      n * ∫ u in l..l+1/(M:ℝ), g u := by
    simpa only [zsmul_eq_mul,Int.cast_natCast] using
      hp.intervalIntegral_add_zsmul_eq (n : ℤ) l (fun _ _ => hg.intervalIntegrable _ _)
  have eq := per M
  rw [mul_one_div,div_self (by positivity : (M:ℝ) ≠ 0)] at eq
  have e : (∫ u in l..l+1, g u) = 1 := by
    unfold g
    rw [UnitAddCircle.intervalIntegral_preimage,hv,hi]
  rw [e] at eq
  let n := ⌈x*M⌉₊
  let b := l+n*(1/(M:ℝ))
  have hb : a+x/2 ≤ b := by
    have h : x ≤ (n:ℝ)/M := (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    unfold b l
    rw [mul_one_div]
    linarith
  have hx0 : 0 ≤ x := by by_contra! h; nlinarith [show (0:ℝ) < M by positivity]
  refine le_trans (b := ∫ u in l..b, g u) ?_ ?_
  · rw [← hv,← integral_indicator (measurable_expandedArc _ _ _),
      ← UnitAddCircle.integral_preimage (a-1/2),intervalIntegral.integral_of_le
        (show l ≤ b by unfold l; linarith)]
    change (∫ u in Ioc _ _, ((↑) ⁻¹' expandedArc a x 1 : Set ℝ).indicator g u) ≤ _
    rw [setIntegral_indicator (measurable_expandedArc _ _ _ |>.preimage (by fun_prop)),
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_set (hg.integrableOn_Icc) (Filter.Eventually.of_forall fun u => hn _)
      (Filter.Eventually.of_forall fun u hu => ?_)
    have h := hu.2
    change (u : Circle1) ∈ expandedArc a x 1 at h
    rw [expandedArc_ball a hx,mem_closedBall,angle_distance u a
      (abs_le.mpr ⟨by linarith [hu.1.1],by linarith [hu.1.2]⟩),abs_le] at h
    exact ⟨by unfold l; linarith [h.1],by linarith [h.2]⟩
  · unfold b
    rw [per]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < M)
    rw [mul_left_comm,← eq,mul_one]
    have ht : (n:ℝ) < x*M+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith

end
end PolydiscLean

