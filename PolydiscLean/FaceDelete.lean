import PolydiscLean.FacePoly
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

variable {d : ℕ}

def faceDelete (j : Fin (d+1)) (w : Fin (d+1) → ℂ) := j.removeNth w

theorem faceDelete_measurable (j : Fin (d+1)) : Measurable (faceDelete j) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (j.succAbove i)

theorem faceDelete_ae (μ : Measure (Fin (d+1) → ℂ)) (j : Fin (d+1))
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+1)) :
    ∀ᵐ w ∂μ.map (faceDelete j), w ∈ closedPolydisc d :=
  (ae_map_iff (faceDelete_measurable j).aemeasurable (measurableSet_polydiscCore d 1)).mpr
    (hμ.mono fun w hw i => hw (j.succAbove i))

set_option maxHeartbeats 700000 in
theorem faceDelete_upper [Nonempty (Fin d)] (μ : Measure (Fin (d+1) → ℂ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ w ∂μ, w ∈ closedPolydisc (d+1)) {p ρ t : ℝ}
    (hp : 0 < p) (hρ : ρ < 1) (ht : t < 0 ∨ ρ ≤ t)
    (hsmall : ∀ᵐ w ∂μ, ∃ j, ‖w j‖ ≤ ρ) :
    polynomialCollarPower μ p t ≤ ENNReal.ofReal (16/(1-ρ)) *
      ∑ j : Fin (d+1), polynomialCollarPower (μ.map (faceDelete j)) p t := by
  classical
  refine iSup_le fun Q => ?_
  let P := Q.val
  let K := ENNReal.ofReal (16/(1-ρ))
  let F := fun (j : Fin (d+1)) (v : Fin d → ℂ) => ∫⁻ u,
    ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) v) P‖ₑ ^ p ∂haar1
  have hm (j) : Measurable (F j) := by
    have h : Measurable (Function.uncurry (fun v (u : Circle1) =>
        ‖MvPolynomial.eval (j.insertNth (boundaryPoint u) v) P‖ₑ ^ p)) :=
      ((facePoly_continuous j P).measurable.comp measurable_swap).eNorm.pow_const _
    exact h.lintegral_prod_right
  let S := fun j => faceDelete j ⁻¹' polydiscCollar d t
  have hs (j) : MeasurableSet (S j) :=
    (measurableSet_polydiscCollar d t).preimage (faceDelete_measurable j)
  let H := fun j => (S j).indicator (F j ∘ faceDelete j)
  have hh (j) : Measurable (H j) := ((hm j).comp (faceDelete_measurable j)).indicator (hs j)
  have hi (j) : (∫⁻ w, H j w ∂μ) ≤ polynomialCollarPower (μ.map (faceDelete j)) p t := by
    have h := facePoly_projection _ (faceDelete_ae μ j hμ) hp j P t
    change (∫⁻ w in polydiscCollar d t, F j w ∂μ.map (faceDelete j)) ≤ _ at h
    rw [setLIntegral_map (measurableSet_polydiscCollar d t) (hm j) (faceDelete_measurable j)] at h
    unfold H
    rw [lintegral_indicator (hs j)]
    exact h.trans ((mul_le_mul' le_rfl Q.property).trans_eq (mul_one _))
  refine le_trans (b := K * ∑ j, ∫⁻ w, H j w ∂μ) ?_
    (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hi j))
  rw [← lintegral_finsetSum' _ (fun j _ => (hh j).aemeasurable),
    ← lintegral_const_mul' _ _ (by unfold K; finiteness)]
  refine le_trans ?_ (setLIntegral_le_lintegral (polydiscCollar (d+1) t) _)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_polydiscCollar (d+1) t),
    ae_restrict_of_ae hsmall] with w hw h
  obtain ⟨j,hj⟩ := h
  have hmem : w ∈ S j := by
    rcases ht with ht|ht
    · exact ⟨Classical.arbitrary _,ht.trans_le (norm_nonneg _)⟩
    obtain ⟨i,hi⟩ := hw
    have hne : i ≠ j := by intro e; subst i; linarith
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨k,hi⟩
  refine (facePoly_majorant hp hρ j P hj).trans (mul_le_mul' le_rfl ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => H i w)
    (fun _ _ => zero_le) (Finset.mem_univ j))
  unfold H
  rw [indicator_of_mem hmem]
  exact le_rfl

end
end PolydiscLean
