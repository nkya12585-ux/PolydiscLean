import PolydiscLean.SchDeleteSum
open MeasureTheory Finset
open scoped ENNReal
namespace PolydiscLean
noncomputable section
variable {d k : ℕ}

def schRoot : DyadicIndex := ⟨0,0⟩

theorem schRoot_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : z ∈ dyadicDisc schRoot := by
  obtain ⟨i,hi⟩ := dyadic_level_cover 0 z hz (by simp [scaleWidth,norm_nonneg])
  have he : i = 0 := by apply Fin.ext; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt))
  subst i
  exact hi

theorem schPair_lower (μ : Measure (Fin d → ℂ)) (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    (e : Fin k ↪ Fin d) {q : ℝ} (hq : 0 < q) :
    schWindowSum (coordMeasure μ e) q ≤ schWindowSum μ q := by
  classical
  let E := fun R : SchIndex k => Function.extend e R (fun _ => schRoot)
  have hi (R : SchIndex k) (i : Fin k) : E R (e i) = R i := e.injective.extend_apply _ _ _
  have hj (R : SchIndex k) (j : Fin d) (h : j ∉ Set.range e) : E R j = schRoot :=
    Function.extend_apply' _ _ _ h
  have he : Function.Injective E := by
    intro R T h
    funext i
    rw [← hi R,← hi T,h]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective he (fun r => schRatio μ r ^ q))
  refine ENNReal.tsum_le_tsum fun R => ENNReal.rpow_le_rpow ?_ hq.le
  have hv : schVolume (E R) = schVolume R := by
    unfold schVolume
    rw [← prod_subset (subset_univ (univ.image e)) (fun j _ hn => by
      rw [hj R j (by simpa using hn)]
      simp [schRoot,scaleWidth]),prod_image e.injective.injOn]
    simp only [hi]
  simp only [schRatio,hv,coordMeasure,Measure.map_apply (coordProj_measurable e)
    (measurableSet_schBox _)]
  refine ENNReal.div_le_div_right (measure_mono_ae ?_) _
  filter_upwards [hc] with w hw
  intro h j
  by_cases hr : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hr
    rw [hi]
    exact h i
  · rw [hj _ _ hr]
    exact schRoot_mem (hw j)

end
end PolydiscLean



