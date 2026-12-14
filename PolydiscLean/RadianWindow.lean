import PolydiscLean.CorMeasure
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace PolydiscLean
noncomputable section

def radianWidth (t : ℝ) := min (2*Real.pi*t) 1

theorem radianWidth_bounds {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    radianWidth t ∈ Ioc (0:ℝ) 1 ∧ t ≤ radianWidth t ∧ radianWidth t ≤ 2*Real.pi*t := by
  have h := ht.1
  exact ⟨⟨lt_min (by positivity) zero_lt_one,min_le_right _ _⟩,
    le_min (by nlinarith [Real.pi_gt_three]) ht.2,min_le_left _ _⟩

def radianWindow (a t : ℝ) :=
  (fun z : Circle1 × ℝ => (z.2 : ℂ) * boundaryPoint z.1) ''
    (expandedArc a t 1 ×ˢ Icc (1-radianWidth t) 1)

theorem radianWindow_subset (a : ℝ) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    radianWindow a t ⊆ discWindow a (radianWidth t) := by
  obtain ⟨hh,hl,_⟩ := radianWidth_bounds ht
  refine image_mono (Set.prod_mono (image_mono ?_) Subset.rfl)
  simp only [one_mul,min_eq_left ht.2,min_eq_left hh.2]
  exact Icc_subset_Icc (by linarith) (by linarith)

def radianBox (a t b u : ℝ) :=
  {w : DiscPoint | w 0 ∈ radianWindow a t ∧ w 1 ∈ radianWindow b u}

def radianAreaPower (μ : Measure DiscPoint) (s : ℝ) :=
  ⨆ (a : ℝ) (t : ℝ) (b : ℝ) (u : ℝ) (_ : t ∈ Ioc (0:ℝ) 1) (_ : u ∈ Ioc (0:ℝ) 1)
    (_ : t*u ≤ s), μ (radianBox a t b u) / (ENNReal.ofReal t * ENNReal.ofReal u)

theorem radianArea_le (μ : Measure DiscPoint) (s : ℝ) :
    radianAreaPower μ s ≤ rectangleAreaPower μ ((2*Real.pi)^2*s) * ENNReal.ofReal ((2*Real.pi)^2) := by
  refine iSup_le fun a => iSup_le fun t => iSup_le fun b => iSup_le fun u =>
    iSup_le fun ht => iSup_le fun hu => iSup_le fun htu => ?_
  obtain ⟨hx,_,hx'⟩ := radianWidth_bounds ht
  obtain ⟨hy,_,hy'⟩ := radianWidth_bounds hu
  have he : radianWidth t * radianWidth u ≤ (2*Real.pi)^2 * (t*u) := by
    convert (mul_le_mul hx' hy' hy.1.le (hx.1.le.trans hx')) using 1
    ring
  have hs := he.trans (mul_le_mul_of_nonneg_left htu (sq_nonneg _))
  have h : μ (bidiscBox 0 a (radianWidth t) b (radianWidth u)) /
      (ENNReal.ofReal (radianWidth t) * ENNReal.ofReal (radianWidth u)) ≤
      rectangleAreaPower μ ((2*Real.pi)^2*s) :=
    le_iSup_of_le a (le_iSup_of_le _ (le_iSup_of_le b (le_iSup_of_le _
      (le_iSup_of_le hx (le_iSup_of_le hy (le_iSup_of_le hs le_rfl))))))
  have hpos := ht.1
  have hpos' := hu.1
  have hposx := hx.1
  have hposy := hy.1
  rw [ENNReal.div_le_iff (by positivity) (by finiteness)] at h ⊢
  have hsub : radianBox a t b u ⊆ bidiscBox 0 a (radianWidth t) b (radianWidth u) :=
    fun _ hw => ⟨radianWindow_subset a ht hw.1,radianWindow_subset b hu hw.2⟩
  rw [mul_assoc (rectangleAreaPower _ _)]
  refine (measure_mono hsub).trans (h.trans (mul_le_mul' le_rfl ?_))
  rw [← ENNReal.ofReal_mul hx.1.le,← ENNReal.ofReal_mul ht.1.le,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal he

theorem OpenExample.radian_limit {Φ W} (H : OpenExample Φ W) :
    Tendsto (radianAreaPower ((torusMeasure 2).map W)) (𝓝[>] 0) (𝓝 0) := by
  let c := (2*Real.pi)^2
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun s => c*s) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_const_nhds (x := c)).mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)),
      (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).mono
        fun _ hs => mul_pos hc hs⟩
  have hh := (ENNReal.continuous_mul_const (a := ENNReal.ofReal c)
    ENNReal.ofReal_ne_top).continuousAt (x := 0) |>.tendsto.comp (H.rect.comp ht)
  rw [zero_mul] at hh
  exact tendsto_nhds_bot_mono' hh (fun s => radianArea_le _ s)

def radianTent (U : Set Torus2) : Set DiscPoint :=
  {w | ∃ (a b : Circle1) (s t : ℝ), s ∈ Ioo (0:ℝ) 1 ∧ t ∈ Ioo (0:ℝ) 1 ∧
    (ball a (s/2) ×ˢ ball b (t/2)) ⊆ U ∧
    (∃ x ∈ ball a (s/2), ∃ r ∈ Ioo (1-2*Real.pi*s) 1, w 0 = (r:ℂ)*boundaryPoint x ∧ 0 < r) ∧
    (∃ y ∈ ball b (t/2), ∃ r ∈ Ioo (1-2*Real.pi*t) 1, w 1 = (r:ℂ)*boundaryPoint y ∧ 0 < r)}

theorem strictTent_radian (U : Set Torus2) : strictTent U ⊆ radianTent U := by
  rintro w ⟨a,b,s,t,hs,ht,h,hx,hy⟩
  have hh {c : Circle1} {q : ℝ} {z : ℂ} (hq : q ∈ Ioo (0:ℝ) 1)
      (hz : z ∈ strictArcWindow c q) :
      ∃ x ∈ ball c (q/2), ∃ r ∈ Ioo (1-2*Real.pi*q) 1, z = (r:ℂ)*boundaryPoint x ∧ 0 < r := by
    obtain ⟨⟨x,r⟩,⟨hxx,hr⟩,rfl⟩ := hz
    change r ∈ Ioo (1-q) 1 at hr
    exact ⟨x,hxx,r,⟨by nlinarith [Real.pi_gt_three,hq.1,hr.1],hr.2⟩,rfl,
      (sub_pos.mpr hq.2).trans hr.1⟩
  exact ⟨a,b,s,t,hs,ht,h,hh hs hx,hh ht hy⟩

end
end PolydiscLean


