import PolydiscLean.RectanglePower
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section

theorem discWindow_depth {a t : ℝ} (ht : t ≤ 1) {z : ℂ} (hz : z ∈ discWindow a t) :
    1-t ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  obtain ⟨⟨x,r⟩,⟨_,hr⟩,rfl⟩ := hz
  change 1-t ≤ ‖(r : ℂ) * boundaryPoint x‖ ∧ ‖(r : ℂ) * boundaryPoint x‖ ≤ 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((sub_nonneg.mpr ht).trans hr.1),
    norm_boundaryPoint, mul_one]
  exact hr

theorem discWindow_shallow_cover (a : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t ≤ 1) :
    ∃ n : ℕ, (n : ℝ)*s ≤ 2*t ∧ ∃ b : Fin n → ℝ,
      {z ∈ discWindow a t | 1-s ≤ ‖z‖} ⊆ ⋃ i, discWindow (b i) s := by
  let n := ⌊t/s⌋₊ + 1
  let l := a-t/2
  have ht0 := hs.trans_le hst
  refine ⟨n,?_,fun i => l + (i.val : ℝ)*s + s/2,?_⟩
  · have h := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht0.le hs.le))
    unfold n
    push_cast
    linarith
  rintro _ ⟨⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩,hr'⟩
  change 1-s ≤ ‖(r : ℂ) * boundaryPoint x‖ at hr'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((sub_nonneg.mpr ht).trans hr.1),
    norm_boundaryPoint, mul_one] at hr'
  obtain ⟨y,hy,rfl⟩ := hx
  simp only [one_mul, min_eq_left ht] at hy
  have hy0 : 0 ≤ y-l := by unfold l; linarith [hy.1]
  have hy1 : y-l ≤ t := by unfold l; linarith [hy.2]
  let i : Fin n := ⟨⌊(y-l)/s⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right hy1 hs.le))⟩
  refine mem_iUnion.mpr ⟨i, ⟨((y : Circle1),r),⟨?_,hr',hr.2⟩,rfl⟩⟩
  refine ⟨y,?_,rfl⟩
  simp only [one_mul, min_eq_left (hst.trans ht)]
  have hi : (i.val : ℝ)*s ≤ y-l :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hy0 hs.le))
  have hi' : y-l < ((i.val : ℝ)+1)*s :=
    (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  constructor <;> linarith

theorem bidiscBox_mass (μ : Measure (Fin 2 → ℂ)) (j : Fin 2) (a b : ℝ)
    {s t u : ℝ} (ht : 0 < t ∧ t ≤ s ∧ t ≤ 1) (hu : 0 < u ∧ u ≤ 1) :
    μ (bidiscBox j a t b u) ≤ rectanglePower μ s * (ENNReal.ofReal t * ENNReal.ofReal u) := by
  apply (ENNReal.div_le_iff (mul_ne_zero (ENNReal.ofReal_pos.mpr ht.1).ne'
    (ENNReal.ofReal_pos.mpr hu.1).ne') (by finiteness)).mp
  unfold rectanglePower
  exact le_iSup_of_le j (le_iSup_of_le a (le_iSup_of_le t (le_iSup_of_le b
    (le_iSup_of_le u (le_iSup_of_le ht (le_iSup_of_le hu le_rfl))))))

theorem bidiscBox_shallow_mass (μ : Measure (Fin 2 → ℂ)) (j : Fin 2) (a b : ℝ)
    {s t u : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1) (hu : 0 < u ∧ u ≤ 1) :
    μ {w ∈ bidiscBox j a t b u | 1-s ≤ ‖w j‖} ≤
      2 * rectanglePower μ s * (ENNReal.ofReal t * ENNReal.ofReal u) := by
  obtain ⟨n,hn,g,hg⟩ := discWindow_shallow_cover a hs hst ht
  have hsub : {w ∈ bidiscBox j a t b u | 1-s ≤ ‖w j‖} ⊆
      ⋃ i, bidiscBox j (g i) s b u := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg ⟨hw.1.1, hw.2⟩)
    exact mem_iUnion.mpr ⟨i,hi,hw.1.2⟩
  have hn' : (n : ℝ≥0∞) * ENNReal.ofReal s ≤ 2 * ENNReal.ofReal t := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hn
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => bidiscBox_mass μ j (g i) b
    ⟨hs,le_rfl,hst.trans ht⟩ hu)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    _ = rectanglePower μ s * ((n : ℝ≥0∞) * ENNReal.ofReal s) * ENNReal.ofReal u := by ac_rfl
    _ ≤ rectanglePower μ s * (2 * ENNReal.ofReal t) * ENNReal.ofReal u :=
      mul_le_mul' (mul_le_mul' le_rfl hn') le_rfl
    _ = _ := by ac_rfl

end
end PolydiscLean
