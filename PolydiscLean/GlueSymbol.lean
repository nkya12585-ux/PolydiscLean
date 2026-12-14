import PolydiscLean.GlueComplete
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

theorem glueSeed_deriv : HasFDerivAt glueSeed ((1/16:ℂ) • ContinuousLinearMap.id ℂ DiscPoint) 0 := by
  let c := fun z : DiscPoint => (1/16:ℂ) * (1-z 0)
  have hd : DifferentiableAt ℂ c 0 := by unfold c; fun_prop
  have hh := hd.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℂ) (0:DiscPoint))
  change HasFDerivAt (fun z => c z • z) _ _
  simpa [c] using hh

namespace GlueRun
variable (G : GlueRun)

theorem symbol :
    ∃ Φ : DiscPoint → DiscPoint, DifferentiableOn ℂ Φ (polydisc 2) ∧
      MapsTo Φ (polydisc 2) (polydisc 2) ∧ Φ 0 = 0 ∧
      HasFDerivAt Φ ((1/16:ℂ) • ContinuousLinearMap.id ℂ DiscPoint) 0 ∧
      ∀ j, Tendsto (fun n => polyHardy 1 (fun z => G.coord j n z - Φ z j)) atTop (𝓝 0) := by
  choose g hg ht hl using G.coord_complete
  let Φ : DiscPoint → DiscPoint := fun w j => g j w
  have hd : DifferentiableOn ℂ Φ (polydisc 2) := differentiableOn_pi.mpr hg
  have hc (w) (hw : w ∈ polydisc 2) :
      Tendsto (fun n => (G.step n).p w) atTop (𝓝 (Φ w)) :=
    tendsto_pi_nhds.mpr fun j => hl j w hw
  have he (w) (hw : w ∈ polydisc 2) (hf : pairFixed w) : Φ w = glueSeed w :=
    tendsto_nhds_unique (hc w hw) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => ((G.step n).fixed w hf).symm))
  have hz : (0:DiscPoint) ∈ polydisc 2 := fun j => by simp
  have h0 : Φ 0 = 0 := by rw [he 0 hz (Or.inl rfl)]; funext j; simp [glueSeed]
  have hb : polydisc 2 = ball (0 : DiscPoint) 1 := by
    ext w
    rw [mem_ball_zero_iff,pi_norm_lt_iff zero_lt_one]
    rfl
  have hm : MapsTo Φ (ball 0 1) (closedBall 0 1) := by
    rw [← hb]
    intro w hw
    refine mem_closedBall_zero_iff.mpr (le_of_tendsto (hc _ hw).norm (Eventually.of_forall fun n => ?_))
    exact (pairPoint_open (G.step n).poly.diff (G.step n).range (fun j => (hw j).le)).le
  refine ⟨Φ,hd,?_,h0,?_,ht⟩
  · rw [hb] at hd ⊢
    intro w hw
    exact mem_ball_zero_iff.mpr ((Complex.norm_le_norm_of_mapsTo_ball hd hm h0
      (mem_ball_zero_iff.mp hw)).trans_lt (mem_ball_zero_iff.mp hw))
  · have hΦ := hd.differentiableAt ((isOpen_polydisc _).mem_nhds hz)
    have hde := pairAxis_deriv hΦ (glueSeed_poly.diff _) (fun w hw hw' =>
      he w ((pi_norm_lt_iff zero_lt_one).mp hw) (hw'.imp_right Or.inl))
    rw [glueSeed_deriv.fderiv] at hde
    exact hde ▸ hΦ.hasFDerivAt

end GlueRun
end
end PolydiscLean
