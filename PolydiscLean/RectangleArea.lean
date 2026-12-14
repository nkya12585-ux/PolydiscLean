import PolydiscLean.InteriorCompact
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def rectangleAreaPower (μ : Measure DiscPoint) (s : ℝ) : ℝ≥0∞ :=
  ⨆ (a : ℝ) (t : ℝ) (b : ℝ) (u : ℝ) (_ : t ∈ Ioc (0:ℝ) 1) (_ : u ∈ Ioc (0:ℝ) 1) (_ : t*u ≤ s),
    μ (bidiscBox 0 a t b u) / (ENNReal.ofReal t * ENNReal.ofReal u)

theorem rectangleArea_zero {μ : Measure DiscPoint} (h : dyadicTail μ = 0) :
    Tendsto (rectangleAreaPower μ) (𝓝[>] 0) (𝓝 0) := by
  have hh := (rectangleTail_bounds μ).2.1
  rw [h,mul_zero] at hh
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨r,hr⟩ := iInf_lt_iff.mp (show rectangleTail μ < ε from hh.trans_lt he)
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] 0, s < r.val*r.val :=
    nhdsWithin_le_nhds (Iio_mem_nhds (mul_pos r.property r.property))
  filter_upwards [hnear] with s hs
  refine le_trans ?_ hr.le
  refine iSup_le fun a => iSup_le fun t => iSup_le fun b => iSup_le fun u =>
    iSup_le fun ht => iSup_le fun hu => iSup_le fun htu => ?_
  by_cases htr : t ≤ r.val
  · exact le_iSup_of_le (0 : Fin 2) (le_iSup_of_le a (le_iSup_of_le t
      (le_iSup_of_le b (le_iSup_of_le u (le_iSup_of_le ⟨ht.1,htr,ht.2⟩
        (le_iSup_of_le ⟨hu.1,hu.2⟩ le_rfl))))))
  · have hur : u ≤ r.val := by
      by_contra! hh'
      exact hs.not_ge ((mul_le_mul (lt_of_not_ge htr).le hh'.le r.property.le ht.1.le).trans htu)
    have heq : bidiscBox 0 a t b u = bidiscBox 1 b u a t := by
      ext w
      exact and_comm
    rw [heq,mul_comm (ENNReal.ofReal t)]
    exact le_iSup_of_le (1 : Fin 2) (le_iSup_of_le b (le_iSup_of_le u
      (le_iSup_of_le a (le_iSup_of_le t (le_iSup_of_le ⟨hu.1,hur,hu.2⟩
        (le_iSup_of_le ⟨ht.1,ht.2⟩ le_rfl))))))

end
end PolydiscLean

