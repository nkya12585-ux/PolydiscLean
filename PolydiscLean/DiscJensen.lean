import PolydiscLean.DiscMean
open MeasureTheory Set Filter AddCircle
namespace PolydiscLean
noncomputable section

abbrev DiscPoint := Fin 2 → ℂ

def DiscJensen (ρ : ℝ) (g : DiscPoint → ℝ) :=
  ∀ f : ℂ → DiscPoint, DifferentiableOn ℂ f unitDisc →
    (∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ ρ) →
    (∀ᵐ u ∂haar1, ContinuousAt f (boundaryPoint u)) →
    g (f 0) ≤ ∫ u, g (f (boundaryPoint u)) ∂haar1

theorem PositivePoles.ae_cont {U : ℂ → ℂ} {A : ℝ} (h : PositivePoles U A) :
    ∀ᵐ u ∂haar1, ContinuousAt U (boundaryPoint u) := by
  induction h with
  | atom a ha =>
    let w : Circle := ⟨a,by change a ∈ Metric.sphere (0:ℂ) 1; simpa using ha⟩
    obtain ⟨v,hv⟩ := (homeomorphCircle (T := (1:ℝ)) one_ne_zero).surjective w
    filter_upwards [show ∀ᵐ u ∂haar1, u ≠ v by simp [ae_iff,measure_singleton]] with u hu
    have hn : a - boundaryPoint u ≠ 0 := by
      refine sub_ne_zero.mpr fun he => hu ?_
      apply (homeomorphCircle (T := (1:ℝ)) one_ne_zero).injective
      rw [hv]
      apply Subtype.ext
      simpa only [boundaryPoint,fourier_one,homeomorphCircle_apply] using he.symm
    unfold phasePole
    exact ((continuous_const (y := a)).add continuous_id).continuousAt.div
      ((continuous_const (y := a)).sub continuous_id).continuousAt hn
  | scale c _ _ ih =>
    filter_upwards [ih] with u hu
    exact continuousAt_const.mul hu
  | add _ _ ih ik =>
    filter_upwards [ih,ik] with u hu hv
    exact hu.add hv

theorem PositivePoles.phase_ae {U : ℂ → ℂ} {A : ℝ} (h : PositivePoles U A)
    (M r : ℝ) (x : Circle1) :
    ∀ᵐ u ∂haar1, ContinuousAt (phaseDisc U M r x) (boundaryPoint u) :=
  h.ae_cont.mono fun _ hu => continuousAt_const.mul (hu.neg.div_const _).cexp

theorem PhaseData.jump_ae (H : PhaseData) (M N : ℤ) (r s : ℝ) (z : Torus2) (a : Circle1) :
    ∀ᵐ u ∂haar1, ContinuousAt (H.jump M N r s z a) (boundaryPoint u) := by
  have h := phaseMix_pos H.hu (arcRepresentative_mem a)
  have k := phaseMix_pos H.hv (arcRepresentative_mem a)
  filter_upwards [h.phase_ae M r z.1,k.phase_ae N s z.2] with u hu hv
  refine continuousAt_pi.mpr fun j => ?_
  fin_cases j
  · exact hu
  · exact hv

end
end PolydiscLean

