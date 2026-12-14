import PolydiscLean.TrigProjection
open MeasureTheory Set Filter AddCircle UnitAddTorus Metric
open scoped Topology ENNReal ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem trigBand_span {g : C(UnitAddTorus (Fin 2),ℂ)}
    (hg : g ∈ Submodule.span ℂ (range (mFourier (d := Fin 2)))) :
    TrigBand (fun _ _ => True) (g ∘ pairCoord) := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    have he : mFourier k ∘ pairCoord = fun x => 1 * char2 (k 0) (k 1) x := by
      funext x
      change (∏ j, fourier (k j) (pairCoord x j)) = _
      rw [Fin.prod_univ_two,one_mul]
      rfl
    rw [he]
    exact .atom _ _ _ trivial
  | zero => exact .zero
  | add _ _ _ _ h k => exact .add h k
  | smul c _ _ h => exact h.scale c

theorem trigBand_dense (f : Torus2 → ℂ) (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ g, TrigBand (fun _ _ => True) g ∧ ∀ x, dist (f x) (g x) < ε := by
  let F : C(UnitAddTorus (Fin 2),ℂ) :=
    ⟨fun x => f (x 0,x 1),hf.comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  have hh : F ∈ (Submodule.span ℂ (range (mFourier (d := Fin 2)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hd⟩ := Metric.mem_closure_iff.mp hh _ he
  exact ⟨_,trigBand_span hg,fun x => (ContinuousMap.dist_apply_le_dist (pairCoord x)).trans_lt hd⟩

theorem trigBand_indicator {U : Set Torus2} (hu : IsOpen U) (hne : Uᶜ.Nonempty) :
    ∃ f : ℕ → Torus2 → ℂ, (∀ n, TrigBand (fun _ _ => True) (f n)) ∧
      (∀ n x, ‖f n x‖ ≤ 2) ∧ ∀ x, Tendsto (fun n => f n x) atTop
        (𝓝 (U.indicator (fun _ => (1:ℂ)) x)) := by
  let g := fun n : ℕ => fun x : Torus2 => ((min 1 (n * infDist x Uᶜ) : ℝ) : ℂ)
  have hc (n) : Continuous (g n) := Complex.continuous_ofReal.comp
    (continuous_const.min (continuous_const.mul (continuous_infDist_pt _)))
  choose f hf hd using fun n => trigBand_dense _ (hc n)
    (sub_pos.mpr (radii n).property.2)
  refine ⟨f,hf,?_,?_⟩
  · intro n x
    have hh : ‖g n x‖ ≤ 1 := by
      unfold g
      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))]
      exact min_le_left _ _
    have ha := hd n x
    rw [dist_comm,dist_eq_norm] at ha
    linarith [norm_sub_norm_le (f n x) (g n x),(radii n).property.1]
  · intro x
    have he : ∀ᶠ n in atTop, g n x = U.indicator (fun _ => (1:ℂ)) x := by
      by_cases hx : x ∈ U
      · have hp := (hu.isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hx)
        obtain ⟨N,hN⟩ := exists_nat_gt (1/infDist x Uᶜ)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hl := (div_lt_iff₀ hp).mp (hN.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ n))
        simp [g,indicator_of_mem hx,min_eq_left hl.le]
      · exact Eventually.of_forall fun n => by
          simp [g,infDist_zero_of_mem (show x ∈ Uᶜ from hx),hx]
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [he,radii_tendsto.eventually
      (Ioi_mem_nhds (show 1-ε < 1 by linarith))] with n hn hm
    rw [← hn,dist_comm]
    exact (hd n x).trans (by change 1-ε < (radii n).val at hm; linarith)

end
end PolydiscLean
