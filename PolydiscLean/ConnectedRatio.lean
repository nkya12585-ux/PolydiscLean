import PolydiscLean.GlueBlowup
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def connectedRatioPower (μ : Measure DiscPoint) (δ : ℝ) :=
  ⨆ Ω : Set (Torus 2), ⨆ _ : IsOpen Ω, ⨆ _ : IsConnected Ω, ⨆ _ : 0 < torusMeasure 2 Ω,
    ⨆ _ : torusMeasure 2 Ω ≤ ENNReal.ofReal δ, μ (openTent Ω) / torusMeasure 2 Ω

theorem StrictBlowup.connected {μ : Measure DiscPoint} [IsFiniteMeasure μ]
    (h : StrictBlowup μ) {ε : ℝ} (he : 0 < ε) : connectedRatioPower μ ε = ∞ := by
  by_contra hn
  let C := (connectedRatioPower μ ε).toReal + 1
  obtain ⟨U,ho,hc,hp,hs,hm⟩ := h ε C he (by unfold C; positivity)
  let Ω := torusLift U
  have hu : torusMeasure 2 Ω = haar2 U := torusLift_mass ho.measurableSet
  have ht : 0 < torusMeasure 2 Ω := by rw [hu]; exact (ENNReal.toReal_pos_iff.mp hp).1
  have hd : torusMeasure 2 Ω ≤ ENNReal.ofReal ε := by
    rw [hu,← ENNReal.ofReal_toReal (measure_ne_top haar2 U)]
    exact ENNReal.ofReal_le_ofReal hs.le
  have ha : μ (openTent Ω) / torusMeasure 2 Ω ≤ connectedRatioPower μ ε :=
    le_iSup_of_le Ω (le_iSup_of_le (torusLift_open ho) (le_iSup_of_le (torusLift_connected hc)
      (le_iSup_of_le ht (le_iSup_of_le hd le_rfl))))
  have hb := (measure_mono (μ := μ) (strictTent_subset (U := U) Subset.rfl)).trans
    ((ENNReal.div_le_iff ht.ne' (measure_ne_top _ _)).mp ha)
  rw [hu] at hb
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hn (measure_ne_top _ _)) hb
  rw [ENNReal.toReal_mul] at hh
  unfold C at hm
  simp only [measureReal_def] at hm hp
  nlinarith

theorem StrictBlowup.open_top {μ : Measure DiscPoint} [IsFiniteMeasure μ]
    (h : StrictBlowup μ) {ε : ℝ} (he : 0 < ε) : openRatioPower μ ε = ∞ := by
  apply top_unique
  rw [← h.connected he]
  refine iSup_le fun Ω => iSup_le fun ho => iSup_le fun _ => iSup_le fun hp => iSup_le fun hs => ?_
  exact le_iSup_of_le Ω (le_iSup_of_le ho (le_iSup_of_le hp (le_iSup_of_le hs le_rfl)))

theorem StrictBlowup.not_vanishing {μ : Measure DiscPoint} [IsFiniteMeasure μ]
    (h : StrictBlowup μ) : ¬ Tendsto (openRatioPower μ) (𝓝[>] 0) (𝓝 0) := by
  intro ht
  obtain ⟨ε,he,hh⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (ht.eventually
    (Iio_mem_nhds (show (0:ℝ≥0∞)<1 by norm_num)))).exists
  change openRatioPower μ ε < 1 at hh
  rw [h.open_top he] at hh
  exact not_top_lt hh

end
end PolydiscLean
