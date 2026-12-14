import PolydiscLean.PhaseDisc
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section

structure PhaseData where
  U : ℂ → ℂ
  V : ℂ → ℂ
  A : ℝ
  pos : 0 < A
  hu : PositivePoles U A
  hv : PositivePoles V A

theorem PhaseData.exists_good {η : ℝ} (hη : 0 < η) :
    ∃ H : PhaseData, haar1 {x | η < |phaseQ H.U H.V x - 1|} < ENNReal.ofReal η := by
  obtain ⟨U,V,A,ha,hu,hv,_,_,he⟩ := lemma_phase hη
  exact ⟨⟨U,V,A,ha,hu,hv⟩,he⟩

theorem arcRepresentative_mem (a : Circle1) : arcRepresentative a ∈ Icc (0:ℝ) 1 := by
  have h : arcRepresentative a ∈ Ioc (0:ℝ) 1 :=
    by simpa [arcRepresentative] using (AddCircle.measurableEquivIoc (1:ℝ) 0 a).property
  exact ⟨h.1.le,by simpa using h.2⟩

set_option maxHeartbeats 1200000 in
theorem phaseAngle_measurable {U : ℂ → ℂ} {A : ℝ} (hu : PositivePoles U A) :
    Measurable (phaseAngle U) := by
  have hm : Measurable U := by
    induction hu with
    | atom a _ =>
      have hc : Measurable (fun _ : ℂ => a) := measurable_const
      exact (hc.add measurable_id).div (hc.sub measurable_id)
    | scale _ _ _ ih => exact measurable_const.mul ih
    | add _ _ ih ik => exact ih.add ik
  exact (Complex.continuous_im.measurable.comp
    (hm.comp continuous_boundaryPoint.measurable)).neg.div_const _

namespace PhaseData
variable (H : PhaseData)

def angle (U : ℂ → ℂ) (a u : Circle1) := phaseAngle (phaseMix H.A U (arcRepresentative a)) u

def shift (M N : ℤ) (a u : Circle1) : Torus2 :=
  (↑(H.angle H.U a u / M), ↑(H.angle H.V a u / N))

def jump (M N : ℤ) (r s : ℝ) (z : Torus2) (a : Circle1) (w : ℂ) : Fin 2 → ℂ :=
  ![phaseDisc (phaseMix H.A H.U (arcRepresentative a)) M r z.1 w,
    phaseDisc (phaseMix H.A H.V (arcRepresentative a)) N s z.2 w]

theorem update (M N : ℤ) (r s : ℝ) (z : Torus2) (a : Circle1) :
    DifferentiableOn ℂ (H.jump M N r s z a) unitDisc ∧
    H.jump M N r s z a 0 =
      ![((r * Real.exp (-H.A/M):ℝ):ℂ) * boundaryPoint z.1,
        ((s * Real.exp (-H.A/N):ℝ):ℂ) * boundaryPoint z.2] ∧
    ∀ u, H.jump M N r s z a (boundaryPoint u) =
      ![(r:ℂ) * boundaryPoint (z + H.shift M N a u).1,
        (s:ℂ) * boundaryPoint (z + H.shift M N a u).2] := by
  have h := phaseMix_pos H.hu (arcRepresentative_mem a)
  have k := phaseMix_pos H.hv (arcRepresentative_mem a)
  refine ⟨?_,?_,?_⟩
  · intro w hw
    refine differentiableWithinAt_pi.mpr fun j => ?_
    fin_cases j
    · exact h.disc_diff M r z.1 w hw
    · exact k.disc_diff N s z.2 w hw
  · funext j
    fin_cases j
    · exact h.disc_center M r z.1
    · exact k.disc_center N s z.2
  · intro u
    funext j
    fin_cases j
    · exact h.disc_boundary M r z.1 u
    · exact k.disc_boundary N s z.2 u

theorem shift_phase {M N : ℤ} (hm : 0 < M) (hn : 0 < N) (a u : Circle1) :
    treePhase M N (H.shift M N a u) =
      ((arcRepresentative a * phaseQ H.U H.V u : ℝ) : Circle1) := by
  unfold treePhase shift angle
  dsimp only
  rw [← QuotientAddGroup.mk_zsmul,← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,zsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hm.ne' : (M:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (N:ℝ) ≠ 0),
    ← phaseMix_difference H.U H.V H.A]
  rfl

end PhaseData
end
end PolydiscLean

