import PolydiscLean.GlueLimit
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section
namespace GlueRun
variable (G : GlueRun)

theorem integrable {F : DiscPoint → ℝ} (hf : Continuous F) :
    Integrable (fun x => F (G.W x)) haar2 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:DiscPoint) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound (hf.measurable.comp G.measurable).aestronglyMeasurable C
    (Eventually.of_forall fun x => hC _ (mem_closedBall_zero_iff.mpr (G.inside x).le))

theorem on_strip (n : ℕ) {F : DiscPoint → ℝ} (hf : Continuous F) {ε : ℝ}
    (h : ∀ x ∈ (G.step n).J, dist (F ((G.step n).u x)) (F (G.W x)) ≤ ε) :
    dist (stripMean (G.step n).J F (G.step n).u) (stripMean (G.step n).J F G.W) ≤
      (G.step n).t * ε := by
  have hi : Integrable (fun x => F ((G.step n).u x)) haar2 :=
    compact_integrable (hf.comp (G.step n).cont)
  have hk := G.integrable hf
  unfold stripMean
  rw [dist_eq_norm,← integral_sub hi.restrict hk.restrict]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hi.restrict.sub hk.restrict).norm (integrable_const ε) ?_).trans_eq
    (by rw [setIntegral_const,smul_eq_mul,(G.step n).mass])
  exact (ae_restrict_mem (G.step n).strip.meas).mono fun x hx =>
    (dist_eq_norm _ _).symm.le.trans (h x hx)

theorem cutoff_lower (n : ℕ) :
    (G.step (n+1)).t / 12 ≤ stripMean (G.step (n+1)).J (G.step (n+1)).D.χ G.W := by
  let s := G.step (n+1)
  have hh := G.on_strip (n+1) s.D.χ.continuous (ε := 1/100)
    (fun x hx => (s.safe x _ (G.close (G.quiet_of_mem hx))).2.1)
  rw [Real.dist_eq,abs_le] at hh
  have hm := (G.move n).mass
  dsimp only [s] at hh
  linarith [(G.step (n+1)).pos]

theorem strip_upper (n : ℕ) {Q : DiscTest} (hQ : DiscUnit Q) :
    stripMean (G.step (n+1)).J (discSq Q) G.W ≤
      (G.step (n+1)).t * (insertBound+1) := by
  let s := G.step (n+1)
  have hh := G.on_strip (n+1) (discSq_cont Q) (ε := 1)
    (fun x hx => (s.safe x _ (G.close (G.quiet_of_mem hx))).2.2 Q hQ)
  rw [Real.dist_eq,abs_le] at hh
  linarith [(G.move n).test Q hQ]

theorem strip_lintegral (n : ℕ) {Q : DiscTest} (hQ : DiscUnit Q) :
    (∫⁻ x in (G.step (n+1)).J, ‖MvPolynomial.eval (G.W x) Q‖ₑ ^ (2:ℝ) ∂haar2) ≤
      ENNReal.ofReal ((G.step (n+1)).t * (insertBound+1)) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (G.strip_upper n hQ))
  unfold stripMean
  rw [ofReal_integral_eq_lintegral_ofReal (G.integrable (discSq_cont Q)).restrict
    (Eventually.of_forall fun _ => sq_nonneg _)]
  refine (lintegral_congr fun x => ?_).le
  simp only [discSq,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm,ENNReal.rpow_two]

end GlueRun
end
end PolydiscLean
