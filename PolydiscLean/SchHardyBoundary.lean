import PolydiscLean.TheoremSch
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

abbrev SchBoundaryL2 (m : ℕ) := Lp ℂ 2 (torusMeasure m)

def schHardyBoundary (m : ℕ) : Submodule ℂ (SchBoundaryL2 m) :=
  (Submodule.span ℂ {u : SchBoundaryL2 m | ∃ f : (Fin m → ℂ) → ℂ,
    ContinuousOn f (closedPolydisc m) ∧ DifferentiableOn ℂ f (polydisc m) ∧
    ∀ᵐ x ∂torusMeasure m, u x = f (schTorus x)}).topologicalClosure

instance (m : ℕ) : CompleteSpace (schHardyBoundary m) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {m d : ℕ}

theorem schBoundary_square (x : SchBoundaryL2 m) :
    ‖x‖ₑ ^ 2 = ∫⁻ w, ‖x w‖ₑ ^ 2 ∂torusMeasure m := by
  rw [Lp.eNorm_def,eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable x)]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_two] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := ⇑x) (μ := torusMeasure m)
      (by norm_num : 0 < (2:ℝ≥0∞).toReal)).symm

theorem schBoundary_closed {f : (Fin m → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (polydisc m))
    (hb : ∀ w ∈ polydisc m, ‖f w‖ ≤ 1) {σ : ℕ → ℕ}
    {u : SchBoundaryL2 m} (ht : ∀ᵐ x ∂torusMeasure m,
      Tendsto (fun n => f (ray x (radii (σ n)).val)) atTop (𝓝 (u x))) :
    u ∈ schHardyBoundary m := by
  let F := fun n (w : Fin m → ℂ) => ((radii (σ n)).val : ℂ) • w
  have hf' (n) : Differentiable ℂ (F n) := by unfold F; fun_prop
  have hmaps (n) : MapsTo (F n) (closedPolydisc m) (polydisc m) := by
    intro w hw j
    change ‖((radii (σ n)).val : ℂ) * w j‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radii _).property.1]
    exact (mul_le_of_le_one_right (radii _).property.1.le (hw j)).trans_lt (radii _).property.2
  let g := fun n (x : Torus m) => f (F n (schTorus x))
  have hcont (n) : ContinuousOn (f ∘ F n) (closedPolydisc m) :=
    hf.continuousOn.comp (hf' n).continuous.continuousOn (hmaps n)
  have hm (n) : MemLp (g n) 2 (torusMeasure m) := by
    have hh : Continuous (g n) := (hcont n).comp_continuous schTorus_continuous
      (fun x j => (norm_boundaryPoint _).le)
    exact MemLp.of_bound hh.aestronglyMeasurable 1 (ae_of_all _ fun x => hb _ (ray_radius_mem x _))
  let v := fun n => (hm n).toLp (g n)
  have hv (n) : v n ∈ schHardyBoundary m :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f ∘ F n,hcont n,
      hf.comp (hf' n).differentiableOn (fun _ hw => hmaps n (fun j => (hw j).le)),
      (hm n).coeFn_toLp⟩)
  change ∀ᵐ x ∂torusMeasure m, Tendsto (fun n => g n x) atTop (𝓝 (u x)) at ht
  have hbound (n) (x) : ‖g n x‖ ≤ 2 := (hb _ (ray_radius_mem x (radii (σ n)))).trans (by norm_num)
  have he (n) : ∀ᵐ x ∂torusMeasure m, (v n - u) x = g n x - u x := by
    filter_upwards [Lp.coeFn_sub (v n) u,(hm n).coeFn_toLp] with x hx hx'
    rw [hx,Pi.sub_apply,show v n x = _ from hx']
  have hd : Tendsto (fun n => ‖v n - u‖ₑ^2) atTop (𝓝 0) := by
    simp_rw [schBoundary_square]
    have hh : (∫⁻ _ : Torus m, (4:ℝ≥0∞)^2 ∂torusMeasure m) ≠ ∞ := by
      rw [lintegral_const,measure_univ,mul_one]; finiteness
    rw [← show (∫⁻ _ : Torus m, (0:ℝ≥0∞) ∂torusMeasure m) = 0 by simp]
    refine tendsto_lintegral_of_dominated_convergence _ (fun n =>
      (Lp.stronglyMeasurable (v n - u)).measurable.enorm.pow_const (2:ℕ)) ?_ hh ?_
    · intro n
      filter_upwards [he n,ht] with x hx hx'
      have hu : ‖u x‖ ≤ 2 := le_of_tendsto hx'.norm (Eventually.of_forall fun j => hbound j x)
      rw [hx,← ofReal_norm]
      apply pow_le_pow_left'
      have hg : ‖g n x‖ ≤ 2 := hbound n x
      simpa using ENNReal.ofReal_le_ofReal
        (show ‖g n x - u x‖ ≤ 4 by linarith [norm_sub_le (g n x) (u x)])
    · filter_upwards [ht,ae_all_iff.mpr he] with x hx hx'
      simp_rw [hx',← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
      simpa only [Function.comp_def,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]
        using (ENNReal.continuous_ofReal.tendsto _).comp ((hx.sub (tendsto_const_nhds (x := u x))).norm.pow 2)
  have hclosed : IsClosed (schHardyBoundary m : Set (SchBoundaryL2 m)) := Submodule.isClosed_topologicalClosure _
  refine hclosed.mem_of_tendsto (f := v) (show Tendsto v atTop (𝓝 u) from ?_) (Eventually.of_forall hv)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp hd
  simp only [Function.comp_def,ENNReal.toReal_pow,ENNReal.toReal_zero,toReal_enorm] at h
  simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

end
end PolydiscLean




