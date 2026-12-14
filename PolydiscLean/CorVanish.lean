import PolydiscLean.PackVanish
open MeasureTheory Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {d : ℕ} {μ : Measure (Fin d → ℂ)} [IsFiniteMeasure μ]
  {hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d} {T : schHardy d →L[ℂ] Lp ℂ 2 μ}

theorem packVanish_sum (hc : ∀ᵐ w ∂μ, w ∈ closedPolydisc d)
    {q : ℝ} (hq : 0 < q) (hf : schWindowSum μ q ≠ ∞) :
    Tendsto (openRatioPower μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ho,hs⟩ := (sch_sum_iff hq μ hc).mp hf
  exact packVanish μ ho (show 1 ≤ q+1 by linarith) (ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1+q⁻¹) hs) (packLift _ hq))

theorem cor_vanish {r : ℝ} (hr : 0 < r) (he : schExtends hc T) (ht : SchClass T r) :
    Tendsto (openRatioPower μ) (𝓝[>] 0) (𝓝 0) :=
  packVanish_sum hc (half_pos hr) ((theorem_sch hc hr).mp ⟨T,he,ht⟩)

theorem cor_weak_vanish {r : ℝ} (hr : 0 < r) (he : schExtends hc T) (ht : SchWeakClass T r) :
    Tendsto (openRatioPower μ) (𝓝[>] 0) (𝓝 0) :=
  packVanish_sum hc (show 0 < 2*(r/2) by positivity)
    (schWeak_window_strong (half_pos hr) ((cor_weak hc hr).mp ⟨T,he,ht⟩))

end
end PolydiscLean
