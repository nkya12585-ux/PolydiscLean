import PolydiscLean.HardyBoundary
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean

theorem hardy_eq_radial_iSup {m : ℕ} {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) {p : ℝ} (hp : 0 < p) :
    let I := fun r : Radius => ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m
    Monotone I ∧ polyHardy p G = ⨆ n, I (radii n) := by
  dsimp only
  have h (r R : Radius) (hr : r ≤ R) :
      (∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m) ≤
        ∫⁻ u, ‖G (ray u R.val)‖ₑ ^ p ∂torusMeasure m := by
    rw [← rotation_mean p r hg,← rotation_mean p R hg]
    exact lintegral_mono fun u => rMean_mono (slice_diff hg u) hp hr
  refine ⟨fun r R h' => h r R h', le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro r
    obtain ⟨n,hn⟩ := radii_cofinal r
    exact (h r (radii n) hn).trans (le_iSup (fun n => ∫⁻ u,
      ‖G (ray u (radii n).val)‖ₑ ^ p ∂torusMeasure m) n)
  · exact iSup_le fun n => le_iSup (fun r : Radius =>
      ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m) (radii n)

theorem hardy_of_cofinal_trace {m : ℕ} {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) {p : ℝ} (hp : 0 < p)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (g : Torus m → ℂ) {C : ℝ}
    (hC : ∀ z ∈ polydisc m, ‖G z‖ ≤ C)
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => G (ray u (radii (σ n)).val)) atTop (𝓝 (g u))) :
    polyHardy p G = ∫⁻ u, ‖g u‖ₑ ^ p ∂torusMeasure m := by
  let I := fun r : Radius => ∫⁻ u, ‖G (ray u r.val)‖ₑ ^ p ∂torusMeasure m
  have hs (r : Radius) (u : Torus m) : ray u r.val ∈ polydisc m := by
    apply ray_maps
    change ‖(r.val:ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
    exact r.property.2
  have hm (r : Radius) : Measurable (fun u => ‖G (ray u r.val)‖ₑ ^ p) := by
    have he : Continuous (fun u : Torus m => ray u r.val) := by
      apply continuous_pi
      intro j
      exact continuous_const.mul ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
    exact ((hg.continuousOn.comp_continuous he (hs r)).measurable.eNorm.pow_const p)
  have b (n : ℕ) : ∀ᵐ u ∂torusMeasure m,
      ‖G (ray u (radii (σ n)).val)‖ₑ ^ p ≤ ENNReal.ofReal C ^ p := ae_of_all _ fun u => by
    apply ENNReal.rpow_le_rpow _ hp.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC _ (hs (radii (σ n)) u))
  have hlim : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => ‖G (ray u (radii (σ n)).val)‖ₑ ^ p) atTop (𝓝 (‖g u‖ₑ ^ p)) := by
    filter_upwards [htrace] with u hu
    exact (ENNReal.continuous_rpow_const.tendsto _).comp hu.eNorm
  have hfinite : (∫⁻ _ : Torus m, ENNReal.ofReal C ^ p ∂torusMeasure m) ≠ ∞ := by
    simp only [lintegral_const,measure_univ,mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have d : Tendsto (fun n => I (radii (σ n))) atTop (𝓝 (∫⁻ u, ‖g u‖ₑ^p ∂torusMeasure m)) :=
    tendsto_lintegral_of_dominated_convergence _ (fun n => hm (radii (σ n))) b hfinite hlim
  obtain ⟨hmono,he⟩ := hardy_eq_radial_iSup hg hp
  rw [he]
  exact tendsto_nhds_unique ((tendsto_atTop_iSup (hmono.comp radii_mono)).comp hσ) d

theorem hardy_of_ae_radial_trace {m : ℕ} {G : (Fin m → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ G (polydisc m)) {p : ℝ} (hp : 0 < p)
    (g : Torus m → ℂ) {C : ℝ}
    (hC : ∀ z ∈ polydisc m, ‖G z‖ ≤ C)
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => G (ray u (radii n).val)) atTop (𝓝 (g u))) :
    polyHardy p G = ∫⁻ u, ‖g u‖ₑ ^ p ∂torusMeasure m := hardy_of_cofinal_trace hg hp id tendsto_id g hC htrace

theorem hardy_pushforward_cofinal {m d : ℕ} {p : ℝ} (hp : 0 < p)
    (Φ : (Fin m → ℂ) → (Fin d → ℂ)) (W : Torus m → (Fin d → ℂ))
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (hW : AEMeasurable W (torusMeasure m)) (f : (Fin d → ℂ) → ℂ) (hf : Continuous f)
    (hg : DifferentiableOn ℂ (f ∘ Φ) (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (closedPolydisc d))
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    polyHardy p (f ∘ Φ) = ∫⁻ w, ‖f w‖ₑ ^ p ∂(torusMeasure m).map W := by
  have hclosed : IsCompact (closedPolydisc d) := by
    change IsCompact {w : Fin d → ℂ | ∀ j, ‖w j‖ ≤ 1}
    have e : {w : Fin d → ℂ | ∀ j, ‖w j‖ ≤ 1} = univ.pi (fun _ => Metric.closedBall (0:ℂ) 1) := by
      ext w
      simp [Set.mem_pi,Metric.mem_closedBall]
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hclosed.exists_bound_of_continuousOn hf.continuousOn
  rw [lintegral_map' ((hf.measurable.eNorm).pow_const p).aemeasurable hW]
  apply hardy_of_cofinal_trace hg hp σ hσ (fun u => f (W u)) (C := C)
  · exact fun z hz => hC _ (hΦ hz)
  · exact htrace.mono (fun u hu => (hf.tendsto (W u)).comp hu)


theorem hardy_pushforward_of_ae_trace {m d : ℕ} {p : ℝ} (hp : 0 < p)
    (Φ : (Fin m → ℂ) → (Fin d → ℂ)) (W : Torus m → (Fin d → ℂ))
    (hW : Measurable W) (f : (Fin d → ℂ) → ℂ) (hf : Continuous f)
    (hg : DifferentiableOn ℂ (f ∘ Φ) (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (closedPolydisc d))
    (htrace : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii n).val)) atTop (𝓝 (W u))) :
    polyHardy p (f ∘ Φ) = ∫⁻ w, ‖f w‖ₑ ^ p ∂(torusMeasure m).map W :=
  hardy_pushforward_cofinal hp Φ W id tendsto_id hW.aemeasurable f hf hg hΦ htrace

variable {m d : ℕ} {Φ : (Fin m → ℂ) → (Fin d → ℂ)}
  {W : Torus m → (Fin d → ℂ)} {σ : ℕ → ℕ}

theorem ray_radius_mem (u : Torus m) (r : Radius) : ray u r.val ∈ polydisc m := by
  apply ray_maps
  change ‖(r.val:ℂ)‖ < 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos r.property.1]
  exact r.property.2

theorem trace_distribution (hc : ContinuousOn Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (closedPolydisc d))
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    AEMeasurable W (torusMeasure m) ∧ IsProbabilityMeasure ((torusMeasure m).map W) ∧
      ∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d := by
  have hw : AEMeasurable W (torusMeasure m) := by
    refine aemeasurable_of_tendsto_metrizable_ae
      (f := fun n u => Φ (ray u (radii (σ n)).val)) atTop ?_ ht
    intro n
    have he : Continuous (fun u : Torus m => ray u (radii (σ n)).val) := by
      apply continuous_pi
      intro j
      exact continuous_const.mul ((fourier (T := (1:ℝ)) 1).continuous.comp (continuous_apply j))
    exact (hc.comp_continuous he (fun u => ray_radius_mem u _)).measurable.aemeasurable
  have hcl : IsClosed (closedPolydisc d) := by
    unfold closedPolydisc
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_apply j).norm continuous_const
  refine ⟨hw, ⟨by rw [Measure.map_apply_of_aemeasurable hw MeasurableSet.univ,
    preimage_univ, measure_univ]⟩, (ae_map_iff hw hcl.measurableSet).mpr ?_⟩
  filter_upwards [ht] with u hu
  exact hcl.mem_of_tendsto hu (Eventually.of_forall fun n => hΦ (ray_radius_mem u _))

theorem trace_of_closed_extension (hc : ContinuousOn Φ (closedPolydisc m)) (u : Torus m) :
    Tendsto (fun n => Φ (ray u (radii n).val)) atTop (𝓝 (Φ (ray u 1))) := by
  have h1 : ray u 1 ∈ closedPolydisc m := by
    intro j
    change ‖(1:ℂ) * boundaryPoint (u j)‖ ≤ 1
    rw [one_mul, show ‖boundaryPoint (u j)‖ = 1 from Circle.norm_coe _]
  have h : Continuous (fun r : ℝ => ray u r) := by
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.mul continuous_const
  apply (hc _ h1).tendsto.comp (f := fun n => ray u (radii n).val)
  exact tendsto_nhdsWithin_iff.mpr ⟨(h.tendsto 1).comp radii_tendsto,
    Eventually.of_forall fun n j => (ray_radius_mem u (radii n) j).le⟩



theorem pushforward_for_holomorphic_tests
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    (hσ : Tendsto σ atTop atTop)
    (ht : ∀ᵐ u ∂torusMeasure m,
      Tendsto (fun n => Φ (ray u (radii (σ n)).val)) atTop (𝓝 (W u))) :
    IsProbabilityMeasure ((torusMeasure m).map W) ∧
    (∀ᵐ w ∂(torusMeasure m).map W, w ∈ closedPolydisc d) ∧
    ∀ p : ℝ, 0 < p → ∀ f : (Fin d → ℂ) → ℂ, Continuous f →
      DifferentiableOn ℂ f (polydisc d) →
      polyHardy p (f ∘ Φ) = ∫⁻ w, ‖f w‖ₑ ^ p ∂(torusMeasure m).map W := by
  have hm : MapsTo Φ (polydisc m) (closedPolydisc d) :=
    fun _ hz j => (hΦ hz j).le
  obtain ⟨hw,hprob,hs⟩ := trace_distribution hd.continuousOn hm ht
  refine ⟨hprob,hs,fun p hp f hf hdf => ?_⟩
  exact hardy_pushforward_cofinal hp Φ W σ hσ hw f hf (hdf.comp hd hΦ) hm ht

theorem hardy_pushforward_closed {p : ℝ} (hp : 0 < p)
    (hd : DifferentiableOn ℂ Φ (polydisc m))
    (hΦ : MapsTo Φ (polydisc m) (polydisc d))
    (hc : ContinuousOn Φ (closedPolydisc m))
    (f : (Fin d → ℂ) → ℂ) (hf : Continuous f)
    (hdf : DifferentiableOn ℂ f (polydisc d)) :
    polyHardy p (f ∘ Φ) =
      ∫⁻ w, ‖f w‖ₑ ^ p ∂(torusMeasure m).map (fun u => Φ (ray u 1)) :=
  (pushforward_for_holomorphic_tests (σ := id) (W := fun u => Φ (ray u 1))
    hd hΦ tendsto_id (ae_of_all _ (trace_of_closed_extension hc))).2.2 p hp f hf hdf

end PolydiscLean
