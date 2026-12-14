import PolydiscLean.PolydiscArea
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem radii_tendsto : Tendsto (fun n => (radii n).val) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / (n+1+1:ℝ)) atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => 1/((↑(n+1):ℝ)+1)) atTop (𝓝 0) at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have g := tendsto_const_nhds.sub h (f := fun _ : ℕ => (1:ℝ))
  simpa [radii,show (2:ℝ)=1+1 by norm_num,add_assoc] using g

variable {m : ℕ}
def closedPolydisc (m : ℕ) : Set (Fin m → ℂ) := {z | ∀ j, ‖z j‖ ≤ 1}

theorem compact_parameter_integral {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X] [TopologicalSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (F : X → Y → ℝ) {S : Set X} (hs : IsCompact S)
    (H₀ : ∀ r ∈ S, Continuous (F r))
    (H : ContinuousOn (fun a : X × Y => F a.1 a.2) (S ×ˢ univ)) :
    ContinuousOn (fun r => ∫ u, F r u ∂μ) S := by
  obtain ⟨C,hC⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn H
  have hcI : ContinuousOn (fun r => ∫ u, F r u ∂μ) (S) := by
    apply continuousOn_of_dominated (μ := μ) (F := F) (bound := fun _ => C)
    · exact fun r hr => (H₀ r hr).aestronglyMeasurable
    · exact fun r hr => ae_of_all _ fun u => hC (r,u) ⟨hr,trivial⟩
    · exact integrable_const _
    · apply ae_of_all
      intro u
      have he : Continuous (fun r : X => (r,u)) := continuous_id.prodMk continuous_const
      exact H.comp he.continuousOn (fun _ hr => ⟨hr,trivial⟩)
  exact hcI

theorem power_integral_conversion {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (g : Y → ℂ)
    {p : ℝ} (hp : 0 < p) (h : Continuous fun u => ‖g u‖^p) :
    (∫⁻ u, ‖g u‖ₑ ^ p ∂μ) = ENNReal.ofReal (∫ u, ‖g u‖^p ∂μ) := by
  have hi : Integrable (fun u => ‖g u‖^p) μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn : 0 ≤ᵐ[μ] (fun u => ‖g u‖^p) := ae_of_all _ fun u => Real.rpow_nonneg (norm_nonneg _) _
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr
  intro u
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,ofReal_norm]

set_option maxHeartbeats 1200000 in
theorem hardy_radial_cont {G : (Fin m → ℂ) → ℂ}
    (hc : ContinuousOn G (closedPolydisc m)) {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun r : ℝ => ∫⁻ u, ‖G (ray u r)‖ₑ ^ p ∂torusMeasure m) (Icc 0 1) := by
  let F : ℝ → Torus m → ℝ := fun r u => ‖G (ray u r)‖^p
  have maps : MapsTo (fun a : ℝ × Torus m => ray a.2 a.1) (Icc 0 1 ×ˢ univ) (closedPolydisc m) := by
    intro a ha j
    change ‖(a.1:ℂ)*boundaryPoint (a.2 j)‖ ≤ 1
    rw [norm_mul,show ‖boundaryPoint (a.2 j)‖ = 1 from Circle.norm_coe _,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha.1.1]
    exact ha.1.2
  have H : ContinuousOn (fun a : ℝ × Torus m => F a.1 a.2) (Icc 0 1 ×ˢ univ) := by
    apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hp.le)
    apply ContinuousOn.norm
    apply hc.comp _ maps
    apply Continuous.continuousOn
    apply continuous_pi
    intro j
    exact (Complex.continuous_ofReal.comp continuous_fst).mul ((fourier 1).continuous.comp ((continuous_apply j).comp continuous_snd))
  have H₀ (r : ℝ) (hr : r ∈ Icc 0 1) : Continuous (F r) := by
    have hray : Continuous (fun u : Torus m => ray u r) := by
      apply continuous_pi
      intro j
      exact continuous_const.mul ((fourier 1).continuous.comp (continuous_apply j))
    have hG : Continuous (fun u : Torus m => G (ray u r)) := by
      apply hc.comp_continuous hray
      intro u j
      change ‖(r:ℂ)*boundaryPoint (u j)‖ ≤ 1
      rw [norm_mul,show ‖boundaryPoint (u j)‖ = 1 from Circle.norm_coe _,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
      exact hr.2
    exact hG.norm.rpow_const (p := p) (fun _ => Or.inr hp.le)
  have hcI : ContinuousOn (fun r => ∫ u, F r u ∂torusMeasure m) (Icc 0 1) :=
    compact_parameter_integral (X := ℝ) (Y := Torus m) (S := Icc 0 1) (torusMeasure m) F isCompact_Icc H₀ H
  let P := fun r : ℝ => ∫⁻ u, ‖G (ray u r)‖ₑ ^ p ∂torusMeasure m
  have eq (r : ℝ) (hr : r ∈ Icc 0 1) : P r = ENNReal.ofReal (∫ u, F r u ∂torusMeasure m) :=
    power_integral_conversion (torusMeasure m) (fun u => G (ray u r)) hp (H₀ r hr)
  exact (ENNReal.continuous_ofReal.comp_continuousOn hcI).congr eq
theorem hardy_closed_boundary {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m))
    (hc : ContinuousOn G (closedPolydisc m)) {p : ℝ} (hp : 0 < p) :
    polyHardy p G = ∫⁻ u, ‖G (ray u 1)‖ₑ ^ p ∂torusMeasure m := by
  let P := fun r : ℝ => ∫⁻ u, ‖G (ray u r)‖ₑ ^ p ∂torusMeasure m
  have hcP : ContinuousOn P (Icc 0 1) := hardy_radial_cont hc hp
  have hm : Monotone (fun r : Radius => P r.val) := by
    intro r R h
    change P r.val ≤ P R.val
    rw [show P r.val = ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m from rfl,
      show P R.val = ∫⁻ u, ‖G (ray u R.val)‖ₑ ^ p ∂torusMeasure m from rfl,
      ← rotation_mean p r hg,← rotation_mean p R hg]
    exact lintegral_mono fun u => rMean_mono (slice_diff hg u) hp h
  have e : polyHardy p G = ⨆ n, P (radii n).val := by
    change (⨆ r : Radius, P r.val) = _
    apply le_antisymm
    · apply iSup_le
      intro r
      obtain ⟨n,hn⟩ := radii_cofinal r
      exact (hm hn).trans (le_iSup (fun n => P (radii n).val) n)
    · exact iSup_le fun n => le_iSup (fun r : Radius => P r.val) (radii n)
  have hinside : ∀ᶠ n in atTop, (radii n).val ∈ Icc (0:ℝ) 1 :=
    Eventually.of_forall fun n => ⟨(radii n).property.1.le,(radii n).property.2.le⟩
  have hh := (hcP 1 (show (1:ℝ) ∈ Icc 0 1 by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨radii_tendsto,hinside⟩)
  rw [e]
  exact tendsto_nhds_unique (tendsto_atTop_iSup (hm.comp radii_mono)) hh
end
end PolydiscLean

