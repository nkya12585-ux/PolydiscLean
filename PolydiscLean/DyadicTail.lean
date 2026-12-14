import PolydiscLean.DyadicPower
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem finite_dyadic_long {s : ℝ} (hs : 0 < s) :
    {i : DyadicIndex | s < scaleWidth i.1}.Finite := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hs (by norm_num : (2:ℝ)⁻¹ < 1)
  let f : (Σ k : Fin n, Fin (2^k.val)) → DyadicIndex := fun i => ⟨i.1.val,i.2⟩
  refine (finite_range f).subset ?_
  rintro ⟨k,i⟩ hk
  have hkn : k < n := by
    by_contra! h
    have hle : scaleWidth k ≤ scaleWidth n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    exact (not_lt_of_ge (hle.trans hn.le)) hk
  exact ⟨⟨⟨k,hkn⟩,i⟩,rfl⟩

theorem dyadicArea_bounds (R : DyadicRectangle) :
    min (scaleWidth R.1.1) (scaleWidth R.2.1) ^ 2 ≤ dyadicArea R ∧
    dyadicArea R ≤ min (scaleWidth R.1.1) (scaleWidth R.2.1) := by
  unfold dyadicArea
  rw [sq]
  exact ⟨mul_le_mul (min_le_left _ _) (min_le_right _ _)
    (le_min (scaleWidth_pos _).le (scaleWidth_pos _).le) (scaleWidth_pos _).le,
    le_min (mul_le_of_le_one_right (scaleWidth_pos _).le (scaleWidth_le_one _))
      (mul_le_of_le_one_left (scaleWidth_pos _).le (scaleWidth_le_one _))⟩

theorem finite_dyadic_large {s : ℝ} (hs : 0 < s) :
    {R : DyadicRectangle | s < dyadicArea R}.Finite := by
  refine ((finite_dyadic_long hs).prod (finite_dyadic_long hs)).subset ?_
  exact fun R h => lt_min_iff.mp (lt_of_lt_of_le h (dyadicArea_bounds R).2)

def dyadicAreaPower (μ : Measure (Fin 2 → ℂ)) (s : ℝ) :=
  ⨆ R : DyadicRectangle, ⨆ (_ : dyadicArea R ≤ s), dyadicRatio μ R

def dyadicTail (μ : Measure (Fin 2 → ℂ)) :=
  ⨅ s : Ioi (0 : ℝ), dyadicAreaPower μ s.val

theorem dyadicAreaPower_limit (μ : Measure (Fin 2 → ℂ)) :
    Tendsto (dyadicAreaPower μ) (𝓝[>] 0) (𝓝 (dyadicTail μ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (iInf_le (fun s : Ioi (0:ℝ) => dyadicAreaPower μ s.val) ⟨t,ht⟩)
  · intro a ha
    obtain ⟨s,hs⟩ := iInf_lt_iff.mp ha
    have hnear : ∀ᶠ t in (𝓝[>] (0:ℝ)), t < s.val :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < s.val from s.property))
    filter_upwards [hnear] with t ht
    refine lt_of_le_of_lt ?_ hs
    exact iSup_mono fun R => iSup_le fun h => le_iSup_of_le (h.trans ht.le) le_rfl

theorem dyadic_small_of_cofinite {P : DyadicRectangle → Prop} (h : ∀ᶠ R in cofinite, P R) :
    ∃ s : Ioi (0:ℝ), ∀ R, dyadicArea R ≤ s.val → P R := by
  classical
  have hf : {R | ¬ P R}.Finite := h
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ R ∈ hf.toFinset, t < dyadicArea R := by
    refine hf.toFinset.eventually_all.mpr fun R _ => ?_
    exact nhdsWithin_le_nhds (Iio_mem_nhds (dyadicArea_pos R))
  obtain ⟨s,hs,hh⟩ := ((eventually_mem_nhdsWithin).and he).exists
  refine ⟨⟨s,hs⟩,fun R hR => Classical.byContradiction fun hn => ?_⟩
  exact (hh R (hf.mem_toFinset.mpr hn)).not_ge hR

theorem dyadicTail_zero_iff (μ : Measure (Fin 2 → ℂ)) :
    dyadicTail μ = 0 ↔ Tendsto (dyadicRatio μ) cofinite (𝓝 0) := by
  constructor
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨s,hs⟩ := iInf_lt_iff.mp (show dyadicTail μ < ε by rwa [h])
    have he : ∀ᶠ R : DyadicRectangle in cofinite, dyadicArea R ≤ s.val := by
      change {R : DyadicRectangle | ¬ dyadicArea R ≤ s.val}.Finite
      simpa only [not_le] using finite_dyadic_large (show 0 < s.val from s.property)
    exact he.mono fun R hR => (le_iSup_of_le R (le_iSup_of_le hR le_rfl) :
      dyadicRatio μ R ≤ dyadicAreaPower μ s.val).trans hs.le
  · intro h
    by_contra! hn
    obtain ⟨ε,hε,he⟩ := exists_between (pos_iff_ne_zero.mpr hn)
    obtain ⟨s,hs⟩ := dyadic_small_of_cofinite (ENNReal.tendsto_nhds_zero.mp h ε hε)
    exact he.not_ge ((iInf_le (fun t : Ioi (0:ℝ) => dyadicAreaPower μ t.val) s).trans
      (iSup_le fun R => iSup_le fun hR => hs R hR))

end
end PolydiscLean
