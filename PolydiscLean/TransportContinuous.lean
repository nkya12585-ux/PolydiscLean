import PolydiscLean.PhaseTransport
open MeasureTheory Set Filter
namespace PolydiscLean
noncomputable section
namespace PhaseData
variable (H : PhaseData)

theorem angle_affine (U : ℂ → ℂ) (a u : Circle1) :
    H.angle U a u = arcRepresentative a * phaseAngle U u +
      (1-arcRepresentative a) * H.A * phaseAngle (phasePole 1) u := by
  simp only [angle,phaseAngle,phaseMix,Complex.add_im,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem angle_measurable {U : ℂ → ℂ} (h : PositivePoles U H.A) :
    Measurable (fun b : Torus2 => H.angle U b.1 b.2) := by
  simp_rw [H.angle_affine]
  have ha : Measurable (fun b : Torus2 => arcRepresentative b.1) := arcRepresentative_measurable.comp measurable_fst
  have hu := phaseAngle_measurable (PositivePoles.atom 1 norm_one)
  exact (ha.mul ((phaseAngle_measurable h).comp measurable_snd)).add
    (((measurable_const.sub ha).mul measurable_const).mul (hu.comp measurable_snd))

theorem shift_measurable (M N : ℤ) : Measurable (fun b : Torus2 => H.shift M N b.1 b.2) :=
  (AddCircle.measurable_mk'.comp ((H.angle_measurable H.hu).div_const (M:ℝ))).prodMk
    (AddCircle.measurable_mk'.comp ((H.angle_measurable H.hv).div_const (N:ℝ)))

theorem transport_measurable (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    {g : Torus2 → ℝ} (hg : Continuous g) :
    Measurable (Function.uncurry (H.transportTerm P M N g)) := by
  have ht : Continuous (treePhase M N) :=
    ((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd)
  have h : Measurable (fun w : Torus2 × Torus2 => w.1 - H.shift M N w.2.1 w.2.2) :=
    measurable_fst.sub ((H.shift_measurable M N).comp measurable_snd)
  change Measurable (fun w : Torus2 × Torus2 => H.transportTerm P M N g w.1 w.2)
  simp only [transportTerm,← H.shifted_phase hm hn]
  exact (hg.measurable.comp h).mul (P.cont.measurable.comp
    ((ht.measurable.comp h).add (measurable_fst.comp measurable_snd)))

set_option maxHeartbeats 1600000 in
theorem transport_continuous (P : PhaseProfile) {M N : ℤ} (hm : 0 < M) (hn : 0 < N)
    {g : Torus2 → ℝ} (hg : Continuous g) :
    Continuous (H.transport P M N g) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hmeas (z : Torus2) : Measurable (H.transportTerm P M N g z) :=
    (H.transport_measurable P hm hn hg).comp (f := fun b : Torus2 => (z,b)) (measurable_const.prodMk measurable_id)
  have hcont (b : Torus2) : Continuous (fun z => H.transportTerm P M N g z b) := by
    have ht : Continuous (treePhase M N) :=
      ((continuous_zsmul _).comp continuous_fst).sub ((continuous_zsmul _).comp continuous_snd)
    exact (hg.comp (continuous_id.sub continuous_const)).mul
      (P.cont.comp (ht.add continuous_const))
  refine continuous_of_dominated (F := H.transportTerm P M N g) (μ := haar2) (bound := fun _ => C*2)
    (fun z => (hmeas z).aestronglyMeasurable) ?_ (integrable_const _) (Eventually.of_forall hcont)
  intro z
  refine Eventually.of_forall fun b => ?_
  rw [transportTerm,norm_mul,Real.norm_eq_abs (P.F _),abs_of_nonneg (P.bounds _).1]
  exact mul_le_mul (hC _ (mem_univ _)) (P.bounds _).2 (P.bounds _).1
    ((norm_nonneg _).trans (hC z (mem_univ _)))

end PhaseData
end
end PolydiscLean

