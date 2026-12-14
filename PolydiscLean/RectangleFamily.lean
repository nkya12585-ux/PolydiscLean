import PolydiscLean.ChainValue
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def oneVector (z : ℂ) : Fin 1 → ℂ := fun _ => z

theorem oneVector_eval (w : Fin 1 → ℂ) : oneVector (w 0) = w := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem oneVector_boundary_integral (G : ℂ → ℂ) (hg : Continuous G) :
    (∫⁻ u, ‖G (boundaryPoint u)‖ₑ ^ 2 ∂haar1) =
      ∫⁻ w : Fin 1 → ℂ, ‖G (w 0)‖ₑ ^ 2 ∂(torusMeasure 1).map boundaryValues := by
  have hmp : MeasurePreserving (fun u : Torus 1 => u 0) (torusMeasure 1) haar1 :=
    measurePreserving_eval (fun _ : Fin 1 => haar1) 0
  have hm : Measurable (fun u => ‖G (boundaryPoint u)‖ₑ ^ 2) :=
    (hg.comp continuous_boundaryPoint).measurable.eNorm.pow_const _
  have hm' : Measurable (fun w : Fin 1 → ℂ => ‖G (w 0)‖ₑ ^ 2) :=
    (hg.measurable.comp (measurable_pi_apply 0)).eNorm.pow_const _
  rw [lintegral_map hm' (measurable_boundaryValues 1)]
  exact (hmp.lintegral_comp hm).symm

theorem chain_family_input {N : ℕ} {a t : Fin N → ℝ} (ht : ∀ i, t i ≤ 1)
    {p : ℝ} (hp : 2 ≤ p) (v : Fin N → (Fin 1 → ℂ) → ℂ)
    (G : Fin N → ℂ → ℂ) (hg : ∀ i, Continuous (G i))
    (he : ∀ w : Fin 1 → ℂ, ∀ i, G i (w 0) = chainValue a t (p/2) (fun k => v k w) i) :
    (∑ i, ENNReal.ofReal (t i) * ∫⁻ u, ‖G i (boundaryPoint u)‖ₑ ^ 2 ∂haar1) ≤
      arcFamilyPower ((torusMeasure 1).map boundaryValues) p
        (fun i => expandedArc (a i) (t i) 3) v := by
  let ν := (torusMeasure 1).map boundaryValues
  let F := fun i (w : Fin 1 → ℂ) => ‖G i (w 0)‖ₑ ^ 2
  have hf (i) : Measurable (F i) :=
    ((hg i).measurable.comp (measurable_pi_apply 0)).eNorm.pow_const _
  have heq (i) : ENNReal.ofReal (t i) * (∫⁻ u, ‖G i (boundaryPoint u)‖ₑ ^ 2 ∂haar1) =
      ∫⁻ w, ENNReal.ofReal (t i) * F i w ∂ν := by
    rw [oneVector_boundary_integral _ (hg i),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [heq]
  rw [← lintegral_finsetSum' (f := fun i w => ENNReal.ofReal (t i) * F i w) _ (fun i _ => (measurable_const.mul (hf i)).aemeasurable)]
  apply lintegral_mono
  intro w
  have hh (i) : ENNReal.ofReal (t i) * F i w =
      ∫⁻ x, (circleArc (a i) (t i)).indicator (fun _ => F i w) x ∂haar1 := by
    rw [lintegral_indicator (measurable_circleArc _ _), lintegral_const,
      Measure.restrict_apply_univ, circleArc_mass _ (ht i), mul_comm]
  simp_rw [hh]
  rw [← lintegral_finsetSum' (f := fun i => (circleArc (a i) (t i)).indicator (fun _ => F i w)) _ (fun i _ =>
    (measurable_const.indicator (measurable_circleArc _ _)).aemeasurable)]
  apply lintegral_mono
  intro x
  simp only [F, he]
  exact chain_input_bound (a := a) ht (by linarith : 1 ≤ p/2) (fun k => v k w) x

set_option maxHeartbeats 700000 in
theorem chain_family_output :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ {N : ℕ} (a t : Fin N → ℝ) (p s : ℝ), 2 ≤ p →
    (∀ i, 0 < t i ∧ t i ≤ s ∧ t i ≤ 1) →
    ∀ μ : Measure (Fin 2 → ℂ), (∀ᵐ w ∂μ, w ∈ closedPolydisc 2) → rectanglePower μ s ≠ ∞ →
    ∀ (j : Fin 2) (v : Fin N → (Fin 1 → ℂ) → ℂ)
    (G : Fin N → ℂ → ℂ), (∀ i, Continuous (G i)) → (∀ i, PeakMeanControl (G i)) →
    (∀ w : Fin 1 → ℂ, ∀ i, G i (w 0) = chainValue a t (p/2) (fun k => v k w) i) →
    testPower p μ (fun i => (fun w => w j) ⁻¹' discWindow (a i) (t i))
      (fun i w => v i (j.removeNth w)) ≤
      ENNReal.ofReal (p/2) * (K * rectanglePower μ s) *
        arcFamilyPower ((torusMeasure 1).map boundaryValues) p
          (fun i => expandedArc (a i) (t i) 3) v := by
  obtain ⟨K,hK,H⟩ := disc_carleson_peak
  refine ⟨K,hK,?_⟩
  intro N a t p s hp ht μ hμ hR j v G hg hcontrol he
  let R := rectanglePower μ s
  let u := fun w : Fin 2 → ℂ => w (j.succAbove 0)
  let W := fun i => (fun w : Fin 2 → ℂ => w j) ⁻¹' discWindow (a i) (t i)
  let F := fun i => (W i).indicator (fun w => ‖G i (u w)‖ₑ ^ 2)
  have hu : Measurable u := measurable_pi_apply _
  have hw (i) : MeasurableSet (W i) :=
    (discWindow_measurable _ _).preimage (measurable_pi_apply _)
  have hf (i) : Measurable (F i) :=
    ((((hg i).measurable.comp hu).eNorm.pow_const 2).indicator (hw i))
  have hbound (i) : (∫⁻ w, F i w ∂μ) ≤ K * R *
      (ENNReal.ofReal (t i) * ∫⁻ x, ‖G i (boundaryPoint x)‖ₑ ^ 2 ∂haar1) := by
    have hv : ∀ᵐ w ∂μ.restrict (W i), ‖u w‖ ≤ 1 :=
      ae_restrict_of_ae (hμ.mono fun _ h => h _)
    have hmass (b l : ℝ) (hl : 0 < l) (hl1 : l ≤ 1) :
        (μ.restrict (W i)) (u ⁻¹' discWindow b l) ≤ R * ENNReal.ofReal (t i) * ENNReal.ofReal l := by
      rw [Measure.restrict_apply ((discWindow_measurable _ _).preimage hu),inter_comm,mul_assoc]
      exact bidiscBox_mass μ j _ _ (ht i) ⟨hl,hl1⟩
    unfold F
    rw [lintegral_indicator (hw i)]
    exact (H _ _ hu hv _ (ENNReal.mul_ne_top hR ENNReal.ofReal_ne_top) hmass
      _ (hg i) (hcontrol i)).trans_eq (by unfold R; ac_rfl)
  unfold testPower
  refine le_trans (b := ∫⁻ w, ENNReal.ofReal (p/2) * ∑ i, F i w ∂μ) ?_ ?_
  · apply lintegral_mono_ae
    filter_upwards [hμ] with w hw'
    have h := chain_output_bound (a := a) (fun i => (ht i).2.2)
      (by linarith : 1 ≤ p/2) (fun k => v k (j.removeNth w)) (hw' j)
    have he' (i) : G i (u w) = chainValue a t (p/2) (fun k => v k (j.removeNth w)) i :=
      he (j.removeNth w) i
    simpa only [F,W,Set.indicator,Set.mem_preimage,he'] using! h
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ (fun i _ => (hf i).aemeasurable),mul_assoc]
    refine mul_le_mul' le_rfl ((Finset.sum_le_sum (fun i _ => hbound i)).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul' le_rfl (chain_family_input (a := a) (fun i => (ht i).2.2) hp v G hg he)

end
end PolydiscLean
