import PolydiscLean.StrictLift
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def StrictBlowup (μ : Measure DiscPoint) :=
  ∀ ε C : ℝ, 0 < ε → 0 < C → ∃ U : Set Torus2, IsOpen U ∧ IsConnected U ∧
    0 < haar2.real U ∧ haar2.real U < ε ∧ C * haar2.real U < μ.real (strictTent U)

theorem strictTent_mono {U V : Set Torus2} (h : U ⊆ V) :
    strictTent U ⊆ strictTent V := by
  rintro w ⟨a,b,s,t,hs,ht,h',hx,hy⟩
  exact ⟨a,b,s,t,hs,ht,h'.trans h,hx,hy⟩

namespace GlueRun
variable (G : GlueRun)

theorem strict_mass (n : ℕ) :
    let s := G.step (n+1)
    s.t/12 ≤ G.law.real (strictTent (s.D.P.omegaSet s.D.B s.K)) := by
  intro s
  let V := strictTent (s.D.P.omegaSet s.D.B s.K)
  have hv : MeasurableSet V := (strictTent_open _).measurableSet
  let A := G.W ⁻¹' V
  have ha : MeasurableSet A := hv.preimage G.measurable
  have he : G.law.real V = haar2.real A := by
    rw [measureReal_def,law,Measure.map_apply G.measurable hv]; rfl
  refine (G.cutoff_lower n).trans ?_
  rw [he]
  have hi := G.integrable s.D.χ.continuous
  have hh : Integrable (A.indicator (fun _ => (1:ℝ))) haar2 :=
    (integrable_const _).indicator ha
  change (∫ x in s.J, s.D.χ (G.W x) ∂haar2) ≤ _
  rw [← integral_indicator s.strip.meas]
  refine (integral_mono (hi.indicator s.strip.meas) hh ?_).trans_eq ?_
  · intro x
    by_cases hx : x ∈ s.J
    · rw [indicator_of_mem hx]
      by_cases hx' : x ∈ A
      · rw [indicator_of_mem hx']
        exact (s.D.cutoff _).2
      · rw [indicator_of_notMem hx']
        exact le_of_eq (Classical.byContradiction fun hn =>
          hx' (s.D.support (subset_tsupport _ (show G.W x ∈ Function.support s.D.χ from hn))))
    · rw [indicator_of_notMem hx]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  · rw [integral_indicator ha,setIntegral_const,smul_eq_mul,mul_one]

theorem blowup : StrictBlowup G.law := by
  intro ε C he hc
  obtain ⟨n,hn⟩ := exists_nat_gt (max (17/ε) (204*C))
  let s := G.step (n+1)
  have hK : (n:ℝ)+1 ≤ s.t * s.K := (G.move n).depth
  have hK' : (n:ℝ)+1 ≤ s.K := hK.trans (mul_le_of_le_one_left (by positivity)
    (by linarith [s.small]))
  have hp : 0 < (s.K:ℝ)+4 := by positivity
  obtain ⟨U,hs,ho,hu,hm⟩ := torusConnected_enlarge (s.D.P.omega_open s.D.B s.K)
    (one_div_pos.mpr hp)
  have hb : haar2.real U ≤ 17/((s.K:ℝ)+4) := by
    refine hm.trans ((add_le_add s.D.area le_rfl).trans_eq ?_)
    rw [← add_div]; norm_num
  refine ⟨U,ho,hu,?_,hb.trans_lt ?_,?_⟩
  · exact (ENNReal.toReal_pos (ho.measure_pos haar2 hu.nonempty).ne' (measure_ne_top _ _))
  · have ht := (div_lt_iff₀ he).mp (max_lt_iff.mp hn).1
    rw [div_lt_iff₀ hp]
    nlinarith
  · have hi : C * (17/((s.K:ℝ)+4)) < s.t/12 := by
      rw [← mul_div_assoc,div_lt_iff₀ hp]
      nlinarith [(max_lt_iff.mp hn).2,s.pos]
    exact ((mul_le_mul_of_nonneg_left hb hc.le).trans_lt hi).trans_le
      ((G.strict_mass n).trans (measureReal_mono (strictTent_mono hs)))

end GlueRun
end
end PolydiscLean
