import PolydiscLean.InputAreaBound
import PolydiscLean.PolydiscWindowTest
import PolydiscLean.CellCone

open MeasureTheory Finset Metric Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def scaleWidth (n : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ n

theorem scaleWidth_pos (n : ℕ) : 0 < scaleWidth n := by
  unfold scaleWidth; positivity

theorem scaleWidth_le_one (n : ℕ) : scaleWidth n ≤ 1 := by
  unfold scaleWidth
  exact pow_le_one₀ (by positivity) (by norm_num)

def discBand (n : ℕ) : Set ℂ :=
  {z : ℂ | scaleWidth n / 2 < 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ scaleWidth n}

theorem measurableSet_discBand (n : ℕ) : MeasurableSet (discBand n) :=
  (measurableSet_lt measurable_const (measurable_const.sub measurable_norm)).inter
    (measurableSet_le (measurable_const.sub measurable_norm) measurable_const)

def meshCell (n : ℕ) (ab : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | z ∈ discBand n ∧ meshLabel (scaleWidth n) z = ab}

theorem measurableSet_meshCell (n : ℕ) (ab : ℤ × ℤ) : MeasurableSet (meshCell n ab) := by
  have heq : {z : ℂ | meshLabel (scaleWidth n) z = ab} =
      {z : ℂ | (ab.1 : ℝ) * (scaleWidth n / 64) ≤ z.re ∧
        z.re < ((ab.1 + 1 : ℤ) : ℝ) * (scaleWidth n / 64)} ∩
      {z : ℂ | (ab.2 : ℝ) * (scaleWidth n / 64) ≤ z.im ∧
        z.im < ((ab.2 + 1 : ℤ) : ℝ) * (scaleWidth n / 64)} := by
    have hh : 0 < scaleWidth n / 64 := div_pos (scaleWidth_pos n) (by norm_num)
    ext z
    simp only [meshLabel, Set.mem_ofPred_eq, Set.mem_inter_iff, Prod.ext_iff,
      Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    push_cast
    rfl
  change MeasurableSet (discBand n ∩ {z : ℂ | meshLabel (scaleWidth n) z = ab})
  rw [heq]
  refine (measurableSet_discBand n).inter ?_
  refine ((measurableSet_le measurable_const Complex.measurable_re).inter
    (measurableSet_lt Complex.measurable_re measurable_const)).inter
    ((measurableSet_le measurable_const Complex.measurable_im).inter
      (measurableSet_lt Complex.measurable_im measurable_const))

theorem discBand_scale_unique {z : ℂ} {n m : ℕ} (hn : z ∈ discBand n) (hm : z ∈ discBand m) :
    n = m := by
  have step {i j : ℕ} (h : i < j) : scaleWidth j ≤ scaleWidth i / 2 := by
    unfold scaleWidth
    have ee : (2 : ℝ)⁻¹ ^ (i + 1) = (2 : ℝ)⁻¹ ^ i / 2 := by rw [pow_succ, div_eq_mul_inv]
    rw [← ee]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  rcases lt_trichotomy n m with h | rfl | h
  · exact ((hm.2.trans (step h)).not_gt hn.1).elim
  · rfl
  · exact ((hn.2.trans (step h)).not_gt hm.1).elim

theorem meshCell_disjoint {p q : ℕ × ℤ × ℤ} (h : p ≠ q) :
    Disjoint (meshCell p.1 p.2) (meshCell q.1 q.2) := by
  rw [Set.disjoint_left]
  intro z hp hq
  apply h
  have hn : p.1 = q.1 := discBand_scale_unique hp.1 hq.1
  refine Prod.ext hn ?_
  rw [← hp.2, ← hq.2, hn]

def meshBox (n : ℕ) : Finset (ℤ × ℤ) :=
  let M : ℤ := 64 * (2 : ℤ) ^ n
  (Finset.Icc (-M) M) ×ˢ (Finset.Icc (-M) M)

theorem mem_meshBox_of_discBand {n : ℕ} {z : ℂ} (hz : z ∈ discBand n) :
    meshLabel (scaleWidth n) z ∈ meshBox n := by
  have hlt1 : ‖z‖ < 1 := by
    have hp : 0 < scaleWidth n / 2 := div_pos (scaleWidth_pos n) zero_lt_two
    linarith [hz.1]
  have hre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt hlt1
  have him : |z.im| < 1 := (Complex.abs_im_le_norm z).trans_lt hlt1
  have hh : 0 < scaleWidth n / 64 := div_pos (scaleWidth_pos n) (by norm_num)
  have hprod : ((64 * (2 : ℤ) ^ n : ℤ) : ℝ) * (scaleWidth n / 64) = 1 := by
    unfold scaleWidth
    push_cast
    rw [inv_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have floor_bd {r : ℝ} (hr : |r| < 1) :
      -(64 * (2 : ℤ) ^ n) ≤ ⌊r / (scaleWidth n / 64)⌋ ∧
      ⌊r / (scaleWidth n / 64)⌋ ≤ 64 * (2 : ℤ) ^ n := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hr
    have hlo : (-(64 * (2 : ℤ) ^ n : ℤ) : ℝ) ≤ r / (scaleWidth n / 64) := by
      rw [le_div_iff₀ hh]
      push_cast at hprod ⊢
      nlinarith
    have hhi : r / (scaleWidth n / 64) < ((64 * (2 : ℤ) ^ n + 1 : ℤ) : ℝ) := by
      rw [div_lt_iff₀ hh]
      push_cast at hprod ⊢
      nlinarith [hh]
    exact ⟨Int.le_floor.mpr hlo, Int.lt_add_one_iff.mp (Int.floor_lt.mpr hhi)⟩
  simp only [meshBox, Finset.mem_product, Finset.mem_Icc, meshLabel]
  exact ⟨floor_bd hre, floor_bd him⟩

open Classical in
def activeMesh (n : ℕ) : Finset (ℤ × ℤ) :=
  (meshBox n).filter (fun ab => (meshCell n ab).Nonempty)

theorem mem_activeMesh_exists {z : ℂ} (hz : z ∈ unitDisc) :
    ∃ n : ℕ, ∃ ab ∈ activeMesh n, z ∈ meshCell n ab := by
  have hd : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hd1 : 1 - ‖z‖ ≤ 1 := sub_le_self 1 (norm_nonneg z)
  obtain ⟨n, lo, hi⟩ := mesh_bounds hd hd1
  have hband : z ∈ discBand n := ⟨by unfold scaleWidth; linarith, lo⟩
  refine ⟨n, meshLabel (scaleWidth n) z, ?_, hband, rfl⟩
  classical
  exact Finset.mem_filter.mpr ⟨mem_meshBox_of_discBand hband, ⟨z, hband, rfl⟩⟩

open Classical in
def cellCenter (p : ℕ × ℤ × ℤ) : ℂ :=
  if h : (meshCell p.1 p.2).Nonempty then h.some else 0

theorem cellCenter_mem {p : ℕ × ℤ × ℤ} (h : (meshCell p.1 p.2).Nonempty) :
    cellCenter p ∈ meshCell p.1 p.2 := by
  classical
  simp only [cellCenter, h, ↓reduceDIte]
  exact h.some_mem

theorem cellCenter_mem_of_active {n : ℕ} {ab : ℤ × ℤ} (hab : ab ∈ activeMesh n) :
    cellCenter (n, ab) ∈ meshCell n ab := by
  classical
  exact cellCenter_mem (Finset.mem_filter.mp hab).2

theorem meshCell_dist_le {p : ℕ × ℤ × ℤ} {u : ℂ} (hu : u ∈ meshCell p.1 p.2) :
    dist u (cellCenter p) ≤ scaleWidth p.1 / 32 := by
  have hc := cellCenter_mem ⟨u, hu⟩
  set h := scaleWidth p.1 / 64
  have hh : 0 < h := div_pos (scaleWidth_pos p.1) (by norm_num)
  have e_re : ⌊u.re / h⌋ = ⌊(cellCenter p).re / h⌋ := by
    have h1 := congrArg Prod.fst hu.2
    have h2 := congrArg Prod.fst hc.2
    exact h1.trans h2.symm
  have e_im : ⌊u.im / h⌋ = ⌊(cellCenter p).im / h⌋ := by
    have h1 := congrArg Prod.snd hu.2
    have h2 := congrArg Prod.snd hc.2
    exact h1.trans h2.symm
  have gap {x y : ℝ} (hf : ⌊x / h⌋ = ⌊y / h⌋) : |x - y| ≤ h := by
    have hx1 := (le_div_iff₀ hh).mp (Int.floor_le (x / h))
    have hx2 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))
    have hy1 := (le_div_iff₀ hh).mp (Int.floor_le (y / h))
    have hy2 := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (y / h))
    rw [hf] at hx1 hx2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have dre := gap e_re
  have dim := gap e_im
  rw [dist_eq_norm]
  have hde : u - cellCenter p = ((u.re - (cellCenter p).re : ℝ) : ℂ) +
      ((u.im - (cellCenter p).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  calc
    ‖u - cellCenter p‖ ≤ ‖((u.re - (cellCenter p).re : ℝ) : ℂ)‖ +
        ‖((u.im - (cellCenter p).im : ℝ) : ℂ) * Complex.I‖ := by
      rw [hde]; exact norm_add_le _ _
    _ = |u.re - (cellCenter p).re| + |u.im - (cellCenter p).im| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ h + h := add_le_add dre dim
    _ = scaleWidth p.1 / 32 := by simp only [h]; ring

def cellArcAngle (p : ℕ × ℤ × ℤ) : ℝ :=
  if p.1 = 0 then 0 else discAngle (cellCenter p)

theorem meshCell_mem_discWindow {p : ℕ × ℤ × ℤ} {u : ℂ} (hu : u ∈ meshCell p.1 p.2) :
    u ∈ discWindow (cellArcAngle p) (scaleWidth p.1) := by
  have hc := cellCenter_mem ⟨u, hu⟩
  have hz1 : ‖u‖ ≤ 1 := by
    have hp : 0 < scaleWidth p.1 / 2 := div_pos (scaleWidth_pos p.1) zero_lt_two
    linarith [hu.1.1]
  rw [mem_discWindow_iff (scaleWidth_le_one p.1) hz1]
  refine ⟨?_, by simpa [one_mul, min_eq_left (scaleWidth_le_one p.1)] using hu.1.2⟩
  by_cases hp0 : p.1 = 0
  · simp [cellArcAngle, hp0, scaleWidth, expandedArc_full]
  · simp only [cellArcAngle, hp0, ↓reduceIte]
    have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
    have htw : scaleWidth p.1 ≤ 1 / 2 := by
      unfold scaleWidth
      have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num) hp1
      simpa using this
    have hu_half : 1 / 2 ≤ ‖u‖ := by linarith [hu.1.2, htw]
    have hdist := meshCell_dist_le hu
    rw [dist_eq_norm] at hdist
    set ξ := boundaryPoint (discAngle u : Circle1)
    set ζ := boundaryPoint (discAngle (cellCenter p) : Circle1)
    have hξ : ‖ξ‖ = 1 := Circle.norm_coe _
    have hζ : ‖ζ‖ = 1 := Circle.norm_coe _
    have hu_eq : (‖u‖ : ℂ) * ξ = u := disc_polar_reconstruction u
    set r := ‖cellCenter p‖
    have hc_eq : (r : ℂ) * ζ = cellCenter p := disc_polar_reconstruction (cellCenter p)
    have htri : ‖(‖u‖ : ℂ) * (ξ - ζ)‖ ≤ 2 * ‖u - cellCenter p‖ := by
      have hid : (‖u‖ : ℂ) * (ξ - ζ) = (u - cellCenter p) + ((r - ‖u‖ : ℝ) : ℂ) * ζ := by
        rw [mul_sub, hu_eq]
        simp only [Complex.ofReal_sub, sub_mul, hc_eq]
        ring
      rw [hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hdiff := abs_norm_sub_norm_le (cellCenter p) u
      rw [norm_sub_rev] at hdiff
      change |r - ‖u‖| ≤ ‖u - cellCenter p‖ at hdiff
      linarith
    have hmul : ‖u‖ * ‖ξ - ζ‖ ≤ scaleWidth p.1 / 16 := by
      have h1 : ‖(‖u‖ : ℂ) * (ξ - ζ)‖ = ‖u‖ * ‖ξ - ζ‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
      rw [h1] at htri
      linarith
    have hchord_u : ‖ξ - ζ‖ ≤ scaleWidth p.1 / 8 := by
      have hhalf : (1 / 2 : ℝ) * ‖ξ - ζ‖ ≤ ‖u‖ * ‖ξ - ζ‖ :=
        mul_le_mul_of_nonneg_right hu_half (norm_nonneg _)
      linarith
    obtain ⟨k, hk⟩ := nearest_lift (discAngle u) (discAngle (cellCenter p))
    have hlow := chord_lower hk
    rw [circle_shift] at hlow
    have hsw : 0 ≤ scaleWidth p.1 := (scaleWidth_pos p.1).le
    have hnear : |discAngle u + (k : ℝ) - discAngle (cellCenter p)| ≤
        min (1 * scaleWidth p.1) 1 / 2 := by
      rw [one_mul, min_eq_left (scaleWidth_le_one p.1)]
      change 4 * |discAngle u + (k : ℝ) - discAngle (cellCenter p)| ≤ ‖ξ - ζ‖ at hlow
      linarith
    obtain ⟨hlo, hhi⟩ := abs_le.mp hnear
    refine ⟨discAngle u + (k : ℝ), ⟨by linarith, by linarith⟩, circle_shift _ _⟩

theorem meshCell_ball_cone {n : ℕ} {ab : ℤ × ℤ} (hab : ab ∈ activeMesh n)
    {η : Circle1} (hη : η ∈ circleArc (cellArcAngle (n, ab)) (scaleWidth n)) :
    Metric.ball (cellCenter (n, ab)) (scaleWidth n / 8) ⊆ cone (8 * (Real.pi + 1)) η := by
  have hc := cellCenter_mem_of_active hab
  by_cases hn : n = 0
  · subst hn
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hc_bd : 1 / 2 < 1 - ‖cellCenter (0, ab)‖ := by simpa [scaleWidth] using hc.1.1
    have hw_norm : ‖w‖ < 5 / 8 := by
      have htri : ‖w‖ ≤ ‖cellCenter (0, ab)‖ + ‖w - cellCenter (0, ab)‖ := by
        simpa using norm_add_le (cellCenter (0, ab)) (w - cellCenter (0, ab))
      have hsc : scaleWidth 0 / 8 = 1 / 8 := by simp [scaleWidth]
      rw [hsc] at hw
      linarith
    refine ⟨show ‖w‖ < 1 by linarith, ?_⟩
    have hwb : ‖w - boundaryPoint η‖ ≤ ‖w‖ + 1 := by
      calc
        ‖w - boundaryPoint η‖ ≤ ‖w‖ + ‖boundaryPoint η‖ := norm_sub_le _ _
        _ = ‖w‖ + 1 := by rw [show ‖boundaryPoint η‖ = 1 from Circle.norm_coe _]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · have hband : scaleWidth n / 2 < 1 - ‖cellCenter (n, ab)‖ ∧
        1 - ‖cellCenter (n, ab)‖ ≤ scaleWidth n := hc.1
    obtain ⟨y, hy, rfl⟩ := hη
    simp only [cellArcAngle, hn, ↓reduceIte] at hy
    have hc_eq : (‖cellCenter (n, ab)‖ : ℂ) *
        boundaryPoint (discAngle (cellCenter (n, ab)) : Circle1) = cellCenter (n, ab) :=
      disc_polar_reconstruction (cellCenter (n, ab))
    rw [← hc_eq]
    refine cell_cone_same_arc (scaleWidth_pos n) (norm_nonneg _) ?_ hband ?_
    · have : 0 < scaleWidth n / 2 := div_pos (scaleWidth_pos n) zero_lt_two
      linarith [hband.1]
    · rw [abs_sub_comm]
      exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩

end
end PolydiscLean
