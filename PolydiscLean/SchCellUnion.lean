import PolydiscLean.SchPartition
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schDiscBand {z : ℂ} {i : DyadicIndex} (hz : z ∈ schDiscCell i) :
    z ∈ discBand i.1 := by
  obtain ⟨ha,hb⟩ := (schDisc_iff i z).mp hz.1
  have he : scaleWidth (i.1+1) = scaleWidth i.1/2 := by unfold scaleWidth; rw [pow_succ]; ring
  exact ⟨he.symm.trans_lt hz.2,by linarith [hb.1]⟩

theorem schDisc_exists {z : ℂ} (hz : ‖z‖ < 1) : ∃ i, z ∈ schDiscCell i := by
  obtain ⟨n,h₁,h₂⟩ := mesh_bounds (sub_pos.mpr hz) (sub_le_self _ (norm_nonneg _))
  obtain ⟨k,hk⟩ := dyadic_level_cover n z hz.le h₁
  refine ⟨⟨n,k⟩,hk,?_⟩
  change (2:ℝ)⁻¹^(n+1) < _
  rw [pow_succ]
  linarith

variable {d : ℕ}

theorem schCell_unique {w : Fin d → ℂ} {R T : SchIndex d}
    (hr : w ∈ schCell R) (ht : w ∈ schCell T) : R = T := by
  funext j
  exact schBase_unique ((schDisc_iff _ _).mp (hr j).1).1 ((schDisc_iff _ _).mp (ht j).1).1
    (discBand_scale_unique (schDiscBand (hr j)) (schDiscBand (ht j)))

theorem schCell_partition (d : ℕ) :
    (⋃ R : SchIndex d, schCell R) = polydisc d := by
  ext w
  constructor
  · intro hw j
    obtain ⟨R,hR⟩ := mem_iUnion.mp hw
    exact sub_pos.mp ((scaleWidth_pos _).trans (hR j).2)
  · intro hw
    choose R hR using fun j => schDisc_exists (hw j)
    exact mem_iUnion.mpr ⟨R,hR⟩

theorem measurableSet_schBox (R : SchIndex d) : MeasurableSet (schBox R) := by
  simp only [schBox,setOf_forall]
  exact MeasurableSet.iInter fun j => (measurableSet_dyadicDisc _).preimage (measurable_pi_apply j)

theorem measurableSet_schCell (R : SchIndex d) : MeasurableSet (schCell R) := by
  simp only [schCell,setOf_forall]
  exact MeasurableSet.iInter fun j => ((measurableSet_dyadicDisc (R j)).inter
    (measurableSet_lt measurable_const (measurable_const.sub measurable_norm))).preimage
      (measurable_pi_apply j)

theorem schCell_integral (μ : Measure (Fin d → ℂ)) (hμ : ∀ᵐ w ∂μ, w ∈ polydisc d)
    (g : (Fin d → ℂ) → ℝ≥0∞) :
    (∫⁻ w, g w ∂μ) = ∑' R, ∫⁻ w in schCell R, g w ∂μ := by
  have hd : Pairwise (fun R T : SchIndex d => Disjoint (schCell R) (schCell T)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hr ht => h (schCell_unique hr ht)
  rw [← lintegral_iUnion measurableSet_schCell hd,schCell_partition,Measure.restrict_eq_self_of_ae_mem hμ]

theorem sch_geometric_pi (d : ℕ) (x : Fin d → ℝ≥0∞) :
    (∑' a : Fin d → ℕ, ∏ j, (x j)^(a j)) = ∏ j, (1-x j)⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left,ih (fun j => x j.succ)]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]

end
end PolydiscLean
