import PolydiscLean.SchLargeSum
import PolydiscLean.SchLargeSet
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]

theorem schUnit_basis {x : schHardy d} (hx : ‖x‖ = 1) :
    ∃ (s : Set (schHardy d)) (b : HilbertBasis s ℂ (schHardy d)) (i : s), b i = x := by
  have ho : Orthonormal ℂ (Subtype.val : ↥({x} : Set (schHardy d)) → schHardy d) := by
    constructor
    · rintro ⟨y,hy⟩
      rw [mem_singleton_iff] at hy
      subst y
      exact hx
    · rintro ⟨y,hy⟩ ⟨z,hz⟩ h
      exact (h (Subtype.ext ((mem_singleton_iff.mp hy).trans
        (mem_singleton_iff.mp hz).symm))).elim
  obtain ⟨s,b,hs,hb⟩ := ho.exists_hilbertBasis_extension
  exact ⟨s,b,⟨x,hs (mem_singleton x)⟩,by rw [hb]⟩

def schFunction (x : schHardy d) (z : Fin d → ℂ) := ⟪schKernel z,x⟫_ℂ

theorem schFunction_measurable (ho : ∀ᵐ z ∂μ, z ∈ polydisc d) (x : schHardy d) :
    AEStronglyMeasurable (schFunction x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun s : Finset (Fin d → ℕ) => fun z => ∑ k ∈ s, schChunk k x z)
    (fun s => (continuous_finsetSum s fun k _ => schChunk_continuous k x).aestronglyMeasurable) ?_
  filter_upwards [ho] with z hz using schChunk_sum x hz

theorem schFunction_unit (ho : ∀ᵐ z ∂μ, z ∈ polydisc d) {x : schHardy d} (hx : ‖x‖ = 1)
    {q : ℝ} (hq : 0 < q) {C : ℝ≥0∞}
    (h : ∀ (s : Set (schHardy d)) (b : HilbertBasis s ℂ (schHardy d)),
      ∑' i, schIntegralPower μ (b i) ^ q ≤ C) :
    eLpNorm (schFunction x) 2 μ ≤ (C ^ q⁻¹) ^ (1/2:ℝ) := by
  obtain ⟨s,b,i,rfl⟩ := schUnit_basis hx
  have hi := (ENNReal.le_tsum (f := fun j => schIntegralPower μ (b j) ^ q) i).trans (h s b)
  have hh := ENNReal.rpow_le_rpow hi (inv_nonneg.mpr hq.le)
  rw [← ENNReal.rpow_mul,mul_inv_cancel₀ hq.ne',ENNReal.rpow_one] at hh
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (schFunction_measurable ho _),
    eLpNorm'_eq_lintegral_eNorm,ENNReal.toReal_ofNat]
  simp_rw [ENNReal.rpow_two]
  exact ENNReal.rpow_le_rpow hh (by norm_num)

end
end PolydiscLean
