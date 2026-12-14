import PolydiscLean.PackOpen
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

open Classical in
def packWeight (μ : Measure (Fin d → ℂ)) (Ω : Set (Torus d)) (R : SchIndex d) :=
  if (schCell R ∩ openTent Ω).Nonempty then schCellRatio μ R else 0

theorem packWeight_le (μ : Measure (Fin d → ℂ)) (Ω : Set (Torus d)) (R : SchIndex d) :
    packWeight μ Ω R ≤ schCellRatio μ R := by
  unfold packWeight
  split <;> simp

theorem packWeight_bound (μ : Measure (Fin d → ℂ)) (ho : ∀ᵐ w ∂μ, w ∈ polydisc d)
    {q : ℝ} (hq : 1 ≤ q) (hf : schCellSum μ q ≠ ∞)
    {Ω : Set (Torus d)} (hΩ : MeasurableSet Ω) :
    μ (openTent Ω) ≤ packCost d * packBound d q *
      (∑' S, packWeight μ Ω S ^ q)^q⁻¹ * torusMeasure d Ω := by
  have hw : ∑' S, packWeight μ Ω S ^ q ≠ ∞ :=
    ne_top_of_le_ne_top hf (ENNReal.tsum_le_tsum fun R =>
      ENNReal.rpow_le_rpow (packWeight_le _ _ _) (zero_le_one.trans hq))
  have hh (R) (hR : packWeight μ Ω R ≠ 0) :
      1 ≤ (50*338:ℝ)^d * packAvg (packIndicator Ω) R := by
    unfold packWeight at hR
    split at hR
    · next h =>
      obtain ⟨w,hw,hu⟩ := h
      exact openTent_cell hΩ hw hu
    · contradiction
  refine le_trans ?_ (packOpen _ hq hw hΩ hh)
  have hm : openTent Ω ≤ᵐ[μ] ⋃ R, schCell R ∩ openTent Ω := by
    filter_upwards [ho] with w hw
    intro h
    rw [← schCell_partition] at hw
    obtain ⟨R,hR⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨R,hR,h⟩
  refine (measure_mono_ae hm).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum ?_))
  intro R
  unfold packWeight
  split
  · rw [← schCell_mass]
    exact measure_mono inter_subset_left
  · next h => simp [not_nonempty_iff_eq_empty.mp h]

theorem pack_tail_zero {α β : Type} {l : Filter β} (g : α → ℝ≥0∞) (hg : ∑' i, g i ≠ ∞)
    (f : β → α → ℝ≥0∞) (h : ∀ t i, f t i ≤ g i)
    (ht : ∀ i, ∀ᶠ t in l, f t i = 0) :
    Tendsto (fun t => ∑' i, f t i) l (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨s,hs⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hg).eventually (gt_mem_nhds hε)).exists
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => ht i)] with t hts
  refine le_trans ?_ (show (∑' i : {j // j ∉ s}, g i) ≤ ε from le_of_lt hs)
  refine schSum_cover (f t) (fun i : {j // j ∉ s} => g i) Subtype.val ?_
  intro i hi
  exact ⟨⟨i,fun hm => hi (hts i hm)⟩,rfl,h t i⟩

end
end PolydiscLean

