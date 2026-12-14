import PolydiscLean.PhaseRealization
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem finite_tail_circle (f : Circle1 → ℝ) (hf : Measurable f) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ haar1 {x | R < |f x|} < ENNReal.ofReal η := by
  let E := fun n : ℕ => {x | (n:ℝ) < |f x|}
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hf)
  have hm : Antitone E := fun i j h x hx => lt_of_le_of_lt (Nat.cast_le.mpr h : (i:ℝ) ≤ j) hx
  have he : ⋂ n, E n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |f x|
    exact hn.asymm (mem_iInter.mp hx n)
  have ht := tendsto_measure_iInter_atTop (μ := haar1) (fun n => (hE n).nullMeasurableSet) hm
    ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_order.mp ht).2 _ (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨n,by exact_mod_cast hn,h⟩

def phaseQ (U V : ℂ → ℂ) (x : Circle1) :=
  ((V (boundaryPoint x)).im - (U (boundaryPoint x)).im) / (2*Real.pi)

theorem lemma_phase {η : ℝ} (hη : 0 < η) :
    ∃ (U V : ℂ → ℂ) (A : ℝ), 0 < A ∧ PositivePoles U A ∧ PositivePoles V A ∧
      U 0 = (A:ℂ) ∧ V 0 = (A:ℂ) ∧
      haar1 {x | η < |phaseQ U V x - 1|} < ENNReal.ofReal η := by
  have hm : Measurable (fun x => poleCoord (boundaryPoint x)) :=
    Complex.continuous_im.measurable.comp
      ((measurable_const.add continuous_boundaryPoint.measurable).div
        (measurable_const.sub continuous_boundaryPoint.measurable))
  obtain ⟨R,hR,h⟩ := finite_tail_circle _ hm hη
  obtain ⟨U,V,A,ha,hu,hv,he⟩ := phase_approx_on_interval hR hη
  refine ⟨U,V,A,ha,hu,hv,hu.center,hv.center,?_⟩
  have hzero : boundaryPoint 0 = 1 := by simp [boundaryPoint,fourier_one]
  refine lt_of_le_of_lt (measure_mono_ae ?_) h
  filter_upwards [show ∀ᵐ x ∂haar1, x ≠ 0 by simp [ae_iff,measure_singleton]] with x hx
  intro hbad
  by_contra hn
  have hn' : boundaryPoint x ≠ 1 := fun hh => hx (boundaryPoint_injective (hh.trans hzero.symm))
  exact (he _ (Circle.norm_coe _) hn' (le_of_not_gt hn)).asymm hbad

end
end PolydiscLean

