import PolydiscLean.Counterexample.PathOrtho
import Mathlib.Analysis.SpecificLimits.Basic

open Finset MeasureTheory
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

theorem minkowski_l2_finset {ι κ : Type*} [MeasurableSpace ι]
    [TopologicalSpace ι] [CompactSpace ι] [BorelSpace ι]
    (s : Finset κ) (μ : κ → Measure ι) [∀ k, IsFiniteMeasure (μ k)]
    (w : κ → ι → ℝ) (hw : ∀ k z, 0 ≤ w k z) (hw_bd : ∀ k, Continuous (w k))
    {G : Finset ℕ} (F : ℕ → κ → ι → ℂ) (hF : ∀ g k, Continuous (F g k)) :
    Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖∑ g ∈ G, F g k z‖ ^ 2 ∂μ k) ≤
      ∑ g ∈ G, Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖F g k z‖ ^ 2 ∂μ k) := by
  classical
  have two_step (A B : κ → ι → ℂ) (hA : ∀ k, Continuous (A k)) (hB : ∀ k, Continuous (B k)) :
      Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k) ≤
        Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k) +
        Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k) := by
    let α := Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k)
    let β := Real.sqrt (∑ k ∈ s, ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k)
    have hα : 0 ≤ α := Real.sqrt_nonneg _
    have hβ : 0 ≤ β := Real.sqrt_nonneg _
    have hα2 : α ^ 2 = ∑ k ∈ s, ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k :=
      Real.sq_sqrt (sum_nonneg fun k _ => integral_nonneg fun z => mul_nonneg (hw k z) (sq_nonneg _))
    have hβ2 : β ^ 2 = ∑ k ∈ s, ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k :=
      Real.sq_sqrt (sum_nonneg fun k _ => integral_nonneg fun z => mul_nonneg (hw k z) (sq_nonneg _))
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg hα hβ, ?_⟩
    by_cases hα0 : α = 0
    · have hA0 : ∀ k ∈ s, (∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k) = 0 := by
        have hs0 : (∑ k ∈ s, ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k) = 0 := by rw [← hα2, hα0]; norm_num
        exact (sum_eq_zero_iff_of_nonneg fun k _ =>
          integral_nonneg fun z => mul_nonneg (hw k z) (sq_nonneg _)).mp hs0
      have hint_eq : ∀ k ∈ s,
          ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k = ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k := by
        intro k hk
        have hI1 : Integrable (fun z => w k z * ‖A k z‖ ^ 2) (μ k) :=
          ((hw_bd k).mul ((hA k).norm.pow 2)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hae : ∀ᵐ z ∂μ k, w k z * ‖A k z‖ ^ 2 = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun z => mul_nonneg (hw k z) (sq_nonneg _)) hI1).mp (hA0 k hk)
        apply integral_congr_ae
        filter_upwards [hae] with z hz
        rcases mul_eq_zero.mp hz with hw0 | ha0
        · simp [hw0]
        · have ha0' : A k z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
          simp [ha0']
      calc
        ∑ k ∈ s, ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k
          = ∑ k ∈ s, ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k := sum_congr rfl hint_eq
        _ = β ^ 2 := hβ2.symm
        _ ≤ (α + β) ^ 2 := pow_le_pow_left₀ hβ (le_add_of_nonneg_left hα) 2
    · by_cases hβ0 : β = 0
      · have hB0 : ∀ k ∈ s, (∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k) = 0 := by
          have hs0 : (∑ k ∈ s, ∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k) = 0 := by rw [← hβ2, hβ0]; norm_num
          exact (sum_eq_zero_iff_of_nonneg fun k _ =>
            integral_nonneg fun z => mul_nonneg (hw k z) (sq_nonneg _)).mp hs0
        have hint_eq : ∀ k ∈ s,
            ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k = ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k := by
          intro k hk
          have hI1 : Integrable (fun z => w k z * ‖B k z‖ ^ 2) (μ k) :=
            ((hw_bd k).mul ((hB k).norm.pow 2)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hae : ∀ᵐ z ∂μ k, w k z * ‖B k z‖ ^ 2 = 0 :=
            (integral_eq_zero_iff_of_nonneg_ae
              (ae_of_all _ fun z => mul_nonneg (hw k z) (sq_nonneg _)) hI1).mp (hB0 k hk)
          apply integral_congr_ae
          filter_upwards [hae] with z hz
          rcases mul_eq_zero.mp hz with hw0 | hb0
          · simp [hw0]
          · have hb0' : B k z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
            simp [hb0']
        calc
          ∑ k ∈ s, ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k
            = ∑ k ∈ s, ∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k := sum_congr rfl hint_eq
          _ = α ^ 2 := hα2.symm
          _ ≤ (α + β) ^ 2 := pow_le_pow_left₀ hα (le_add_of_nonneg_right hβ) 2
      · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
        have hpt (k : κ) (z : ι) : w k z * ‖A k z + B k z‖ ^ 2 ≤
            (1 + β / α) * (w k z * ‖A k z‖ ^ 2) + (1 + α / β) * (w k z * ‖B k z‖ ^ 2) := by
          have hsq : ‖A k z + B k z‖ ^ 2 ≤ (‖A k z‖ + ‖B k z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
          have ham : 2 * ‖A k z‖ * ‖B k z‖ ≤ (β / α) * ‖A k z‖ ^ 2 + (α / β) * ‖B k z‖ ^ 2 := by
            have h0 : 0 ≤ (Real.sqrt (β / α) * ‖A k z‖ - Real.sqrt (α / β) * ‖B k z‖) ^ 2 :=
              sq_nonneg _
            have h1 : Real.sqrt (β / α) * Real.sqrt (α / β) = 1 := by
              rw [← Real.sqrt_mul (div_pos hβp hαp).le]
              have hmul : (β / α) * (α / β) = 1 := by field_simp
              rw [hmul, Real.sqrt_one]
            nlinarith [Real.sq_sqrt (div_pos hβp hαp).le, Real.sq_sqrt (div_pos hαp hβp).le]
          have htri : ‖A k z + B k z‖ ^ 2 ≤
              (1 + β / α) * ‖A k z‖ ^ 2 + (1 + α / β) * ‖B k z‖ ^ 2 := by
            nlinarith
          have hwz := hw k z
          nlinarith
        calc
          ∑ k ∈ s, ∫ z, w k z * ‖A k z + B k z‖ ^ 2 ∂μ k
            ≤ ∑ k ∈ s, ∫ z, ((1 + β / α) * (w k z * ‖A k z‖ ^ 2) +
                (1 + α / β) * (w k z * ‖B k z‖ ^ 2)) ∂μ k := by
              apply sum_le_sum
              intro k _
              apply integral_mono
              · exact ((hw_bd k).mul (((hA k).add (hB k)).norm.pow 2)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              · exact (((hw_bd k).mul ((hA k).norm.pow 2)).const_mul _).add
                  (((hw_bd k).mul ((hB k).norm.pow 2)).const_mul _) |>.integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              · exact hpt k
          _ = (1 + β / α) * α ^ 2 + (1 + α / β) * β ^ 2 := by
              have hia (k : κ) : Integrable (fun z => (1 + β / α) * (w k z * ‖A k z‖ ^ 2)) (μ k) :=
                (((hw_bd k).mul ((hA k).norm.pow 2)).const_mul _).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              have hib (k : κ) : Integrable (fun z => (1 + α / β) * (w k z * ‖B k z‖ ^ 2)) (μ k) :=
                (((hw_bd k).mul ((hB k).norm.pow 2)).const_mul _).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)
              have hsplit (k : κ) :
                  (∫ z, ((1 + β / α) * (w k z * ‖A k z‖ ^ 2) +
                    (1 + α / β) * (w k z * ‖B k z‖ ^ 2)) ∂μ k) =
                  (1 + β / α) * (∫ z, w k z * ‖A k z‖ ^ 2 ∂μ k) +
                  (1 + α / β) * (∫ z, w k z * ‖B k z‖ ^ 2 ∂μ k) := by
                rw [integral_add (hia k) (hib k), integral_const_mul, integral_const_mul]
              simp_rw [hsplit, sum_add_distrib, ← mul_sum, ← hα2, ← hβ2]
          _ = (α + β) ^ 2 := by field_simp; ring
  induction G using Finset.induction_on with
  | empty => simp
  | @insert g G hg ih =>
    simp_rw [sum_insert hg]
    have hstep := two_step (F g) (fun k z => ∑ g' ∈ G, F g' k z) (hF g)
      (fun k => continuous_finsetSum G fun g' _ => hF g' k)
    exact hstep.trans (add_le_add le_rfl ih)

def freqWindow (B L K i : ℕ) : Finset Index2 :=
  (Finset.range (L * freq B K 0 i) ×ˢ Finset.range (L * revFreq B K 0 i)).map
    ⟨fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)), fun p q h => by
      cases p; cases q; simp_all⟩

theorem mem_freqWindow_iff {B L K i a b : ℕ} :
    ((a : ℤ), (b : ℤ)) ∈ freqWindow B L K i ↔
      a < L * freq B K 0 i ∧ b < L * revFreq B K 0 i := by
  rw [freqWindow, Finset.mem_map]
  constructor
  · rintro ⟨⟨a', b'⟩, hmem, heq⟩
    simp only [Finset.mem_product, Finset.mem_range] at hmem
    have h1 : (a' : ℤ) = (a : ℤ) := congrArg Prod.fst heq
    have h2 : (b' : ℤ) = (b : ℤ) := congrArg Prod.snd heq
    rw [Int.ofNat_inj] at h1 h2
    subst h1; subst h2
    exact hmem
  · intro h
    refine ⟨⟨a, b⟩, ?_, rfl⟩
    simpa [Finset.mem_product, Finset.mem_range] using h

def leafLow (B K i : ℕ) (u : Index2) : ℕ :=
  min (depthAt B K i u.1) (depthAt B K (2 ^ K - 1 - i) u.2)

def leafHigh (B K i : ℕ) (u : Index2) : ℕ :=
  max (depthAt B K i u.1) (depthAt B K (2 ^ K - 1 - i) u.2)

theorem leafLow_le_leafHigh (B K i : ℕ) (u : Index2) :
    leafLow B K i u ≤ leafHigh B K i u := min_le_max

theorem leafHigh_le (B K i : ℕ) (u : Index2) : leafHigh B K i u ≤ K :=
  max_le (depth_bound _ _ _ _) (depth_bound _ _ _ _)

theorem poly_split_finset {κ : Type*} [DecidableEq κ] (S : Finset Index2) (T : Finset κ)
    (tag : Index2 → κ) (htag : ∀ u ∈ S, tag u ∈ T) (f : Index2 → ℂ) (z : Torus2) :
    poly S f z = ∑ t ∈ T, poly (S.filter fun u => tag u = t) f z := by
  unfold poly
  rw [Finset.sum_fiberwise_of_maps_to (g := tag) htag]

theorem weight_eq_norm_real {B D : ℕ} (K i : ℕ) (c : Digit D → ℂ)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (t : ℂ))
    (z : Torus2) :
    weight B K i c z = (‖weight B K i c z‖ : ℂ) := by
  unfold weight
  rw [norm_prod, Complex.ofReal_prod]
  apply prod_congr rfl
  intro j _
  obtain ⟨t, a, _, e⟩ := hF (pathFreq B K i j) (pathFreq B K (2 ^ K - 1 - i) j) z
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg a]

theorem weighted_poly_norm_sq_eq {W : Torus2 → ℂ}
    (hwr : ∀ z, W z = (‖W z‖ : ℂ)) (S : Finset Index2) (f : Index2 → ℂ) :
    ((∫ z, ‖W z‖ * ‖poly S f z‖ ^ 2 ∂haar2 : ℝ) : ℂ) =
      ∫ z, W z * (poly S f z * conj (poly S f z)) ∂haar2 := by
  have he (z : Torus2) : ((‖W z‖ * ‖poly S f z‖ ^ 2 : ℝ) : ℂ) =
      W z * (poly S f z * conj (poly S f z)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hwr z, Complex.mul_conj']
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ he)

theorem mod_disjoint_interval {h h' g : ℕ} (hne : h ≠ h')
    (hmod : h % (g + 1) = h' % (g + 1)) :
    h + g < h' ∨ h' + g < h := by
  rcases Nat.lt_trichotomy h h' with hlt | rfl | hgt
  · left
    have hdiv : g + 1 ∣ h' - h := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
    omega
  · exact absurd rfl hne
  · right
    have hdiv : g + 1 ∣ h - h' := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdiv
    omega

theorem residue_class_bound {B D : ℕ} (hB : 2 * D + 2 ≤ B) (K i : ℕ)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (t : ℂ))
    (S : Finset Index2) (f : Index2 → ℂ) (hn : ∀ u ∈ S, 0 ≤ u.1 ∧ 0 ≤ u.2)
    (g r : ℕ) :
    let P := fun h : ℕ => S.filter fun u =>
      leafLow B K i u = h ∧ leafHigh B K i u = h + g
    ∫ z, ‖weight B K i c z‖ *
        ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2 ∂haar2 ≤
      ∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r),
        (2 : ℝ) ^ (h + 1) * ∑ u ∈ P h, ‖f u‖ ^ 2 := by
  classical
  dsimp only
  set H := (Finset.range (K + 1)).filter (· % (g + 1) = r)
  set P := fun h : ℕ => S.filter fun u =>
    leafLow B K i u = h ∧ leafHigh B K i u = h + g
  have hw : Continuous (weight B K i c) := cont_variable B K i (fun _ => c)
  have hwr := weight_eq_norm_real (B := B) K i c hF
  have hint (h1 h2 : ℕ) : Integrable (fun z => weight B K i c z *
      (poly (P h1) f z * conj (poly (P h2) f z))) haar2 :=
    (hw.mul ((cont_poly _ _).mul (cont_poly _ _).star)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hortho (h1 h2 : ℕ) (hh1 : h1 ∈ H) (hh2 : h2 ∈ H) (hne : h1 ≠ h2) :
      (∫ z, weight B K i c z * (poly (P h1) f z * conj (poly (P h2) f z)) ∂haar2) = 0 := by
    have hdisj := mod_disjoint_interval hne
      ((Finset.mem_filter.mp hh1).2.trans (Finset.mem_filter.mp hh2).2.symm)
    exact (ortho hB K i c hc hF (P h1) (P h2) f f h1 (h1 + g) h2 (h2 + g)
      (fun u hu => hn u (Finset.mem_filter.mp hu).1)
      (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u hu => (Finset.mem_filter.mp hu).2)).1 hdisj
  have hL : ((∫ z, ‖weight B K i c z‖ * ‖∑ h ∈ H, poly (P h) f z‖ ^ 2 ∂haar2 : ℝ) : ℂ) =
      ∑ h ∈ H, ∫ z, weight B K i c z * (poly (P h) f z * conj (poly (P h) f z)) ∂haar2 := by
    have he1 (z : Torus2) : ((‖weight B K i c z‖ * ‖∑ h ∈ H, poly (P h) f z‖ ^ 2 : ℝ) : ℂ) =
        ∑ h1 ∈ H, ∑ h2 ∈ H, weight B K i c z * (poly (P h1) f z * conj (poly (P h2) f z)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hwr z, ← Complex.mul_conj', map_sum,
        sum_mul]
      simp_rw [Finset.mul_sum]
      try (apply sum_congr rfl; intro h1 _; apply sum_congr rfl; intro h2 _; simp only [mul_assoc])
    rw [← integral_complex_ofReal]
    simp_rw [he1]
    rw [integral_finsetSum _ fun h1 _ => integrable_finsetSum _ fun h2 _ => hint h1 h2]
    apply sum_congr rfl
    intro h1 hh1
    rw [integral_finsetSum _ fun h2 _ => hint h1 h2, sum_eq_single h1]
    · intro h2 hh2 hne; exact hortho h1 h2 hh1 hh2 hne.symm
    · intro hno; exact absurd hh1 hno
  have hL_real : ∫ z, ‖weight B K i c z‖ * ‖∑ h ∈ H, poly (P h) f z‖ ^ 2 ∂haar2 =
      ∑ h ∈ H, ∫ z, ‖weight B K i c z‖ * ‖poly (P h) f z‖ ^ 2 ∂haar2 := by
    have hR : ((∑ h ∈ H, ∫ z, ‖weight B K i c z‖ * ‖poly (P h) f z‖ ^ 2 ∂haar2 : ℝ) : ℂ) =
        ∑ h ∈ H, ∫ z, weight B K i c z * (poly (P h) f z * conj (poly (P h) f z)) ∂haar2 := by
      rw [Complex.ofReal_sum]
      exact sum_congr rfl fun h _ => weighted_poly_norm_sq_eq hwr (P h) f
    exact Complex.ofReal_injective (hL.trans hR.symm)
  rw [hL_real]
  apply sum_le_sum
  intro h _
  have hbd := (ortho hB K i c hc hF (P h) (P h) f f h (h + g) h (h + g)
    (fun u hu => hn u (Finset.mem_filter.mp hu).1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
    (fun u hu => (Finset.mem_filter.mp hu).2)).2
  rw [parseval2] at hbd
  exact hbd

theorem gap_slice_bound {B D : ℕ} (hB : 2 * D + 2 ≤ B) (K i : ℕ)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (t : ℂ))
    (S : Finset Index2) (f : Index2 → ℂ) (hn : ∀ u ∈ S, 0 ≤ u.1 ∧ 0 ≤ u.2) (g : ℕ) :
    let G := S.filter fun u => leafHigh B K i u - leafLow B K i u = g
    ∫ z, ‖weight B K i c z‖ * ‖poly G f z‖ ^ 2 ∂haar2 ≤
      (g + 1 : ℝ) * ∑ h ∈ Finset.range (K + 1), (2 : ℝ) ^ (h + 1) *
        ∑ u ∈ G.filter (fun u => leafLow B K i u = h), ‖f u‖ ^ 2 := by
  classical
  dsimp only
  set G := S.filter fun u => leafHigh B K i u - leafLow B K i u = g
  set P := fun h : ℕ => S.filter fun u =>
    leafLow B K i u = h ∧ leafHigh B K i u = h + g
  have hpart_h (z : Torus2) :
      poly G f z = ∑ h ∈ Finset.range (K + 1), poly (P h) f z := by
    have hs := poly_split_finset G (Finset.range (K + 1)) (leafLow B K i)
      (fun u _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((leafLow_le_leafHigh B K i u).trans (leafHigh_le B K i u)))) f z
    rw [hs]
    apply sum_congr rfl
    intro h _
    congr 1
    ext u
    simp only [G, P, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, hdiff⟩, hlow⟩
      have hle := leafLow_le_leafHigh B K i u
      exact ⟨hu, hlow, by omega⟩
    · rintro ⟨hu, hlow, hhigh⟩
      exact ⟨⟨hu, by omega⟩, hlow⟩
  have hpart_r (z : Torus2) :
      poly G f z = ∑ r ∈ Finset.range (g + 1),
        ∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z := by
    rw [hpart_h z]
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun h _ => Finset.mem_range.mpr (Nat.mod_lt h (Nat.succ_pos g)))
      (fun h => poly (P h) f z)
  have hcs (z : Torus2) : ‖poly G f z‖ ^ 2 ≤
      (g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1),
        ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2 := by
    rw [hpart_r z]
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (g + 1))
      (fun _ => (1 : ℝ))
      (fun r => ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at h0
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h0
  have hint_l : Integrable (fun z => ‖weight B K i c z‖ * ‖poly G f z‖ ^ 2) haar2 :=
    ((cont_variable B K i (fun _ => c)).norm.mul ((cont_poly G f).norm.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_r (r : ℕ) : Integrable (fun z => ‖weight B K i c z‖ *
      ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2) haar2 :=
    ((cont_variable B K i (fun _ => c)).norm.mul
      ((continuous_finsetSum _ fun h _ => cont_poly (P h) f).norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    ∫ z, ‖weight B K i c z‖ * ‖poly G f z‖ ^ 2 ∂haar2
      ≤ ∫ z, (g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1), ‖weight B K i c z‖ *
          ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2 ∂haar2 := by
        apply integral_mono hint_l
        · exact ((integrable_finsetSum _ fun r _ => hint_r r).const_mul _)
        · intro z
          dsimp only
          have heq : (g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1), ‖weight B K i c z‖ *
              ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2 =
              ‖weight B K i c z‖ * ((g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1),
              ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2) := by
            rw [← Finset.mul_sum]; ring
          rw [heq]
          exact mul_le_mul_of_nonneg_left (hcs z) (norm_nonneg _)
    _ = (g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1), ∫ z, ‖weight B K i c z‖ *
          ‖∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r), poly (P h) f z‖ ^ 2 ∂haar2 := by
        rw [integral_const_mul, integral_finsetSum _ fun r _ => hint_r r]
    _ ≤ (g + 1 : ℝ) * ∑ r ∈ Finset.range (g + 1),
          ∑ h ∈ (Finset.range (K + 1)).filter (· % (g + 1) = r),
            (2 : ℝ) ^ (h + 1) * ∑ u ∈ P h, ‖f u‖ ^ 2 := by
        gcongr with r _
        exact residue_class_bound hB K i c hc hF S f hn g r
    _ = (g + 1 : ℝ) * ∑ h ∈ Finset.range (K + 1), (2 : ℝ) ^ (h + 1) *
          ∑ u ∈ G.filter (fun u => leafLow B K i u = h), ‖f u‖ ^ 2 := by
        congr 1
        rw [Finset.sum_fiberwise_of_maps_to
          (fun h _ => Finset.mem_range.mpr (Nat.mod_lt h (Nat.succ_pos g)))]
        apply sum_congr rfl
        intro h _
        congr 2
        ext u
        simp only [G, P, Finset.mem_filter]
        constructor
        · rintro ⟨hu, hlow, hhigh⟩; exact ⟨⟨hu, by omega⟩, hlow⟩
        · rintro ⟨⟨hu, hdiff⟩, hlow⟩; exact ⟨hu, hlow, by have := leafLow_le_leafHigh B K i u; omega⟩

theorem nat_linear_le_pow (n : ℕ) : (n : ℝ) + 1 ≤ 4 * ((5 : ℝ) / 4) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ ((5 : ℝ) / 4) ^ n := one_le_pow₀ (by norm_num)
    calc
      ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 1 + 1 := by push_cast; ring
      _ ≤ 4 * ((5 : ℝ) / 4) ^ n + ((5 : ℝ) / 4) ^ n := add_le_add ih hpow
      _ = 4 * ((5 : ℝ) / 4) ^ (n + 1) := by rw [pow_succ]; ring

def fourierConstant : ℝ :=
  (∑' g : ℕ, 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g) ^ 2

theorem fourier_series_bound (g : ℕ) :
    2 * Real.sqrt ((g : ℝ) + 1) * Real.sqrt ((2 : ℝ)⁻¹ ^ g) ≤
      8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g := by
  have hs : Real.sqrt ((g : ℝ) + 1) ≤ (g : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [show (0 : ℝ) ≤ g from Nat.cast_nonneg g]
  have h2 : Real.sqrt ((2 : ℝ)⁻¹ ^ g) = (1 / Real.sqrt 2) ^ g := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / Real.sqrt 2) ^ g)]
    congr 1
    calc
      (2 : ℝ)⁻¹ ^ g = ((1 / Real.sqrt 2) ^ 2) ^ g := by
        congr 1; rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
      _ = ((1 / Real.sqrt 2) ^ g) ^ 2 := by rw [pow_right_comm]
  rw [h2]
  calc
    2 * Real.sqrt ((g : ℝ) + 1) * (1 / Real.sqrt 2) ^ g
      ≤ 2 * (4 * ((5 : ℝ) / 4) ^ g) * (1 / Real.sqrt 2) ^ g := by
        gcongr
        exact hs.trans (nat_linear_le_pow g)
    _ = 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g := by
        calc
          2 * (4 * ((5 : ℝ) / 4) ^ g) * (1 / Real.sqrt 2) ^ g
            = 8 * (((5 : ℝ) / 4) ^ g * (1 / Real.sqrt 2) ^ g) := by ring
          _ = 8 * (((5 : ℝ) / 4) * (1 / Real.sqrt 2)) ^ g := by rw [← mul_pow]
          _ = 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g := by simp only [mul_one_div]

theorem fourier_estimate {B D K L : ℕ} (hB : 2 * D + 2 ≤ B) (hBL : 4 * L < B)
    (c : Digit D → ℂ) (hc : c (zeroDigit D) = 1)
    (hF : ∀ x y : ℤ, ∀ z : Torus2, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧
      (∑ m : Digit D, c m * char2 (m.val * x) (-(m.val * y)) z) = (t : ℂ))
    (U : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → ℂ) (d : ℕ → ℕ × ℕ → ℂ)
    (hd : ∀ i u, ‖d i u‖ ≤ 1) :
    (2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
      ∫ z, ‖weight B K i c z‖ *
        ‖poly ((freqWindow B L K i).filter fun u => (u.1.toNat, u.2.toNat) ∈ U)
          (fun u => coeff (u.1.toNat, u.2.toNat) * d i (u.1.toNat, u.2.toNat)) z‖ ^ 2 ∂haar2 ≤
      fourierConstant * ∑ u ∈ U, ‖coeff u‖ ^ 2 := by
  classical
  let S (i : ℕ) : Finset Index2 :=
    (freqWindow B L K i).filter fun u => (u.1.toNat, u.2.toNat) ∈ U
  let fi (i : ℕ) (u : Index2) : ℂ :=
    coeff (u.1.toNat, u.2.toNat) * d i (u.1.toNat, u.2.toNat)
  have hS_nn (i : ℕ) : ∀ u ∈ S i, 0 ≤ u.1 ∧ 0 ≤ u.2 := by
    intro u hu
    obtain ⟨hw, _⟩ := Finset.mem_filter.mp hu
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
    exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  let F (g i : ℕ) (z : Torus2) : ℂ :=
    poly ((S i).filter fun u => leafHigh B K i u - leafLow B K i u = g) (fi i) z
  have hpoly_eq (i : ℕ) (z : Torus2) :
      poly (S i) (fi i) z = ∑ g ∈ Finset.range (K + 1), F g i z := by
    apply poly_split_finset (S i) (Finset.range (K + 1))
      (fun u => leafHigh B K i u - leafLow B K i u)
    intro u _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_of_le_add ((leafHigh_le B K i u).trans (Nat.le_add_right K _))))
  have hmink := minkowski_l2_finset (Finset.range (2 ^ K)) (fun _ => haar2)
    (fun i z => ‖weight B K i c z‖) (fun _ _ => norm_nonneg _)
    (fun i => (cont_variable B K i (fun _ => c)).norm)
    (G := Finset.range (K + 1)) F (fun g i => cont_poly _ _)
  simp_rw [← hpoly_eq] at hmink
  have hgap_bd (g : ℕ) :
      (2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K), ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2 ≤
        4 * ((g : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g * ∑ u ∈ U, ‖coeff u‖ ^ 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.range (2 ^ K)) fun i _ =>
      gap_slice_bound hB K i c hc hF (S i) (fi i) (hS_nn i) g
    have h2 : ∑ i ∈ Finset.range (2 ^ K),
          (g + 1 : ℝ) * ∑ h ∈ Finset.range (K + 1), (2 : ℝ) ^ (h + 1) *
            ∑ u ∈ ((S i).filter fun u => leafHigh B K i u - leafLow B K i u = g).filter
              (fun u => leafLow B K i u = h), ‖fi i u‖ ^ 2 ≤
        (g + 1 : ℝ) * ∑ u ∈ U,
          (4 * (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ g) * ‖coeff u‖ ^ 2 := by
      have hterm_le (i : ℕ) (u : Index2) (_ : u ∈ S i) :
          ‖fi i u‖ ^ 2 ≤ ‖coeff (u.1.toNat, u.2.toNat)‖ ^ 2 := by
        unfold fi
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hd i _))
      have hi_bd (i : ℕ) :
          ∑ h ∈ Finset.range (K + 1), (2 : ℝ) ^ (h + 1) *
            ∑ u ∈ ((S i).filter fun u => leafHigh B K i u - leafLow B K i u = g).filter
              (fun u => leafLow B K i u = h), ‖fi i u‖ ^ 2 ≤
          ∑ u ∈ U,
            if ((u.1 : ℤ), (u.2 : ℤ)) ∈ S i ∧
                leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) - leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = g
            then (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2 else 0 := by
        calc
          _ ≤ ∑ h ∈ Finset.range (K + 1),
                ∑ u ∈ ((S i).filter fun u => leafHigh B K i u - leafLow B K i u = g).filter
                  (fun u => leafLow B K i u = h),
                  (2 : ℝ) ^ (leafLow B K i u + 1) * ‖coeff (u.1.toNat, u.2.toNat)‖ ^ 2 := by
              apply sum_le_sum; intro h _
              rw [Finset.mul_sum]
              apply sum_le_sum; intro u hu
              obtain ⟨huG, hlow⟩ := Finset.mem_filter.mp hu
              rw [hlow]
              exact mul_le_mul_of_nonneg_left (hterm_le i u (Finset.mem_filter.mp huG).1) (by positivity)
          _ = ∑ u ∈ (S i).filter fun u => leafHigh B K i u - leafLow B K i u = g,
                (2 : ℝ) ^ (leafLow B K i u + 1) * ‖coeff (u.1.toNat, u.2.toNat)‖ ^ 2 := by
              exact Finset.sum_fiberwise_of_maps_to
                (s := (S i).filter fun u => leafHigh B K i u - leafLow B K i u = g)
                (t := Finset.range (K + 1))
                (g := fun u => leafLow B K i u)
                (fun u _ => Finset.mem_range.mpr
                  (Nat.lt_succ_of_le ((leafLow_le_leafHigh B K i u).trans (leafHigh_le B K i u))))
                (fun u => (2 : ℝ) ^ (leafLow B K i u + 1) *
                  ‖coeff (u.1.toNat, u.2.toNat)‖ ^ 2)
          _ = ∑ u ∈ U,
                if ((u.1 : ℤ), (u.2 : ℤ)) ∈ S i ∧
                    leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) - leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = g
                then (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2 else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun x _ => (x.1.toNat, x.2.toNat)) ?_ ?_ ?_ ?_
              · intro x hx
                obtain ⟨hxS, hdiff⟩ := Finset.mem_filter.mp hx
                have hx_nn := hS_nn i x hxS
                have hxc : ((x.1.toNat : ℤ), (x.2.toNat : ℤ)) = x := by
                  ext <;> exact Int.toNat_of_nonneg (by first | exact hx_nn.1 | exact hx_nn.2)
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxS).2,
                  by rw [hxc]; exact ⟨hxS, hdiff⟩⟩
              · intro x hx y hy hxy
                have hx_nn := hS_nn i x (Finset.mem_filter.mp hx).1
                have hy_nn := hS_nn i y (Finset.mem_filter.mp hy).1
                have hxc : ((x.1.toNat : ℤ), (x.2.toNat : ℤ)) = x := by
                  ext <;> exact Int.toNat_of_nonneg (by first | exact hx_nn.1 | exact hx_nn.2)
                have hyc : ((y.1.toNat : ℤ), (y.2.toNat : ℤ)) = y := by
                  ext <;> exact Int.toNat_of_nonneg (by first | exact hy_nn.1 | exact hy_nn.2)
                have h1 : x.1.toNat = y.1.toNat := congrArg Prod.fst hxy
                have h2 : x.2.toNat = y.2.toNat := congrArg Prod.snd hxy
                rw [← hxc, ← hyc, h1, h2]
              · intro u hu
                obtain ⟨huU, huS, hud⟩ := Finset.mem_filter.mp hu
                refine ⟨((u.1 : ℤ), (u.2 : ℤ)), Finset.mem_filter.mpr ⟨huS, hud⟩, ?_⟩
                simp
              · intro x hx
                have hx_nn := hS_nn i x (Finset.mem_filter.mp hx).1
                have hxc : ((x.1.toNat : ℤ), (x.2.toNat : ℤ)) = x := by
                  ext <;> exact Int.toNat_of_nonneg (by first | exact hx_nn.1 | exact hx_nn.2)
                dsimp only
                rw [hxc]
      calc
        ∑ i ∈ Finset.range (2 ^ K),
              (g + 1 : ℝ) * ∑ h ∈ Finset.range (K + 1), (2 : ℝ) ^ (h + 1) *
                ∑ u ∈ ((S i).filter fun u => leafHigh B K i u - leafLow B K i u = g).filter
                  (fun u => leafLow B K i u = h), ‖fi i u‖ ^ 2
          ≤ ∑ i ∈ Finset.range (2 ^ K),
              (g + 1 : ℝ) * ∑ u ∈ U,
                if ((u.1 : ℤ), (u.2 : ℤ)) ∈ S i ∧
                    leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) - leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = g
                then (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2 else 0 := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hi_bd i) (by positivity)
        _ = (g + 1 : ℝ) * ∑ u ∈ U, ∑ i ∈ Finset.range (2 ^ K),
              if ((u.1 : ℤ), (u.2 : ℤ)) ∈ S i ∧
                  leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) - leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = g
              then (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2 else 0 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (g + 1 : ℝ) * ∑ u ∈ U, (4 * (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ g) * ‖coeff u‖ ^ 2 := by
            gcongr with u hu
            let V := validLeaves B L K u.1 u.2
            have hcp := countpaths B L K u.1 u.2 hBL
            let W_u := (Finset.range (2 ^ K)).filter fun i =>
              ((u.1 : ℤ), (u.2 : ℤ)) ∈ S i ∧
                leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) - leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = g
            rw [← Finset.sum_filter]
            change ∑ i ∈ W_u, (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2 ≤ _
            have hsub : W_u ⊆ V := by
              intro i hi
              obtain ⟨hir, hiS, _⟩ := Finset.mem_filter.mp hi
              have hfw := (Finset.mem_filter.mp hiS).1
              rw [mem_freqWindow_iff] at hfw
              exact Finset.mem_filter.mpr ⟨hir, hfw⟩
            by_cases hne : W_u.Nonempty
            · obtain ⟨i0, hi0⟩ := hne
              set h0 := low B K u.1 u.2 i0
              have hlow_eq (i : ℕ) (hi : i ∈ W_u) :
                  leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = h0 :=
                hcp.2.1 i (hsub hi) i0 (hsub hi0)
              have hcard : W_u.card ≤ 2 * 2 ^ (K - (h0 + g)) := by
                refine (Finset.card_le_card ?_).trans (hcp.2.2 (h0 + g))
                intro i hi
                refine Finset.mem_filter.mpr ⟨hsub hi, ?_⟩
                have hdiff := (Finset.mem_filter.mp hi).2.2
                have hlow_i : low B K u.1 u.2 i = h0 := hlow_eq i hi
                change high B K u.1 u.2 i = h0 + g
                have hlow_def : leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) = low B K u.1 u.2 i := rfl
                have hhigh_def : leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ)) = high B K u.1 u.2 i := rfl
                have hle_i : low B K u.1 u.2 i ≤ high B K u.1 u.2 i :=
                  leafLow_le_leafHigh B K i ((u.1 : ℤ), (u.2 : ℤ))
                rw [hlow_def, hhigh_def, hlow_i] at hdiff
                omega
              have hhk : h0 + g ≤ K := by
                have hdiff := (Finset.mem_filter.mp hi0).2.2
                have hhi_le : high B K u.1 u.2 i0 ≤ K := leafHigh_le B K i0 ((u.1 : ℤ), (u.2 : ℤ))
                have hle_i : low B K u.1 u.2 i0 ≤ high B K u.1 u.2 i0 :=
                  leafLow_le_leafHigh B K i0 ((u.1 : ℤ), (u.2 : ℤ))
                have hlow_def : leafLow B K i0 ((u.1 : ℤ), (u.2 : ℤ)) = low B K u.1 u.2 i0 := rfl
                have hhigh_def : leafHigh B K i0 ((u.1 : ℤ), (u.2 : ℤ)) = high B K u.1 u.2 i0 := rfl
                rw [hlow_def, hhigh_def] at hdiff
                change low B K u.1 u.2 i0 = h0 at *
                omega
              calc
                ∑ i ∈ W_u, (2 : ℝ) ^ (leafLow B K i ((u.1 : ℤ), (u.2 : ℤ)) + 1) * ‖coeff u‖ ^ 2
                  = ∑ _i ∈ W_u, (2 : ℝ) ^ (h0 + 1) * ‖coeff u‖ ^ 2 := by
                    apply Finset.sum_congr rfl; intro i hi; rw [hlow_eq i hi]
                _ = (W_u.card : ℝ) * ((2 : ℝ) ^ (h0 + 1) * ‖coeff u‖ ^ 2) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * 2 ^ (K - (h0 + g)) : ℝ) * ((2 : ℝ) ^ (h0 + 1) * ‖coeff u‖ ^ 2) := by
                    gcongr
                    exact_mod_cast hcard
                _ = (4 * (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ g) * ‖coeff u‖ ^ 2 := by
                    have hid : (2 : ℝ) * (2 : ℝ) ^ (K - (h0 + g)) * (2 : ℝ) ^ (h0 + 1) =
                        4 * (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ g := by
                      rw [inv_pow]
                      have h2g : (2 : ℝ) ^ g ≠ 0 := by positivity
                      field_simp [h2g]
                      have e1 : K - (h0 + g) + (h0 + 1) + g = K + 1 := by omega
                      calc
                        (2 : ℝ) * (2 : ℝ) ^ (K - (h0 + g)) * (2 : ℝ) ^ (h0 + 1) * (2 : ℝ) ^ g
                          = (2 : ℝ) * ((2 : ℝ) ^ (K - (h0 + g)) * (2 : ℝ) ^ (h0 + 1) * (2 : ℝ) ^ g) := by ring
                        _ = (2 : ℝ) * (2 : ℝ) ^ (K - (h0 + g) + (h0 + 1) + g) := by
                            rw [← pow_add, ← pow_add]
                        _ = (2 : ℝ) * (2 : ℝ) ^ (K + 1) := by rw [e1]
                        _ = 4 * (2 : ℝ) ^ K := by rw [pow_succ]; ring
                    rw [← mul_assoc, hid]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
              positivity
    calc
      (2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K), ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2
        ≤ (2 : ℝ)⁻¹ ^ K * ((g + 1 : ℝ) * ∑ u ∈ U,
            (4 * (2 : ℝ) ^ K * (2 : ℝ)⁻¹ ^ g) * ‖coeff u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 4 * ((g : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g * ∑ u ∈ U, ‖coeff u‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
          have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
          rw [inv_pow]
          field_simp [h2K]
  have hr_bd (g : ℕ) :
      Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
        ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2) ≤
      (8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g) * Real.sqrt (∑ u ∈ U, ‖coeff u‖ ^ 2) := by
    refine (Real.sqrt_le_sqrt (hgap_bd g)).trans ?_
    rw [Real.sqrt_mul (by positivity),
      show 4 * ((g : ℝ) + 1) * (2 : ℝ)⁻¹ ^ g =
        (4 * ((g : ℝ) + 1)) * (2 : ℝ)⁻¹ ^ g from by ring,
      Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (4 : ℝ) = 2 from by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact mul_le_mul_of_nonneg_right (fourier_series_bound g) (Real.sqrt_nonneg _)
  have hsqrt_total :
      Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
        ∫ z, ‖weight B K i c z‖ * ‖poly (S i) (fi i) z‖ ^ 2 ∂haar2) ≤
      Real.sqrt fourierConstant * Real.sqrt (∑ u ∈ U, ‖coeff u‖ ^ 2) := by
    have hpush : ∀ g ∈ Finset.range (K + 1),
        Real.sqrt ((2 : ℝ)⁻¹ ^ K) * Real.sqrt (∑ i ∈ Finset.range (2 ^ K),
          ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2) =
        Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
          ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2) := fun g _ =>
      (Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ K) _).symm
    have hmul2 :
        Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ x ∈ Finset.range (2 ^ K),
          ∫ z, ‖weight B K x c z‖ * ‖poly (S x) (fi x) z‖ ^ 2 ∂haar2) ≤
        ∑ g ∈ Finset.range (K + 1),
          Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
            ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2) := by
      calc
        Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ x ∈ Finset.range (2 ^ K),
            ∫ z, ‖weight B K x c z‖ * ‖poly (S x) (fi x) z‖ ^ 2 ∂haar2)
          = Real.sqrt ((2 : ℝ)⁻¹ ^ K) * Real.sqrt (∑ x ∈ Finset.range (2 ^ K),
              ∫ z, ‖weight B K x c z‖ * ‖poly (S x) (fi x) z‖ ^ 2 ∂haar2) :=
            Real.sqrt_mul (by positivity) _
        _ ≤ Real.sqrt ((2 : ℝ)⁻¹ ^ K) * ∑ g ∈ Finset.range (K + 1),
              Real.sqrt (∑ k ∈ Finset.range (2 ^ K),
                ∫ z, ‖weight B K k c z‖ * ‖F g k z‖ ^ 2 ∂haar2) :=
            mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg _)
        _ = ∑ g ∈ Finset.range (K + 1),
              Real.sqrt ((2 : ℝ)⁻¹ ^ K) * Real.sqrt (∑ k ∈ Finset.range (2 ^ K),
                ∫ z, ‖weight B K k c z‖ * ‖F g k z‖ ^ 2 ∂haar2) :=
            Finset.mul_sum _ _ _
        _ = ∑ g ∈ Finset.range (K + 1),
              Real.sqrt ((2 : ℝ)⁻¹ ^ K * ∑ i ∈ Finset.range (2 ^ K),
                ∫ z, ‖weight B K i c z‖ * ‖F g i z‖ ^ 2 ∂haar2) :=
            Finset.sum_congr rfl hpush
    refine hmul2.trans ?_
    refine (Finset.sum_le_sum fun g _ => hr_bd g).trans ?_
    rw [← Finset.sum_mul]
    have hs_pos : 0 ≤ ∑' g : ℕ, 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g :=
      tsum_nonneg fun g => by positivity
    have hsum_eq : Real.sqrt fourierConstant =
        ∑' g : ℕ, 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g :=
      Real.sqrt_sq hs_pos
    rw [hsum_eq]
    have hratio : ((5 : ℝ) / 4) / Real.sqrt 2 < 1 := by
      rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
      have hsq : ((5 : ℝ) / 4) ^ 2 < 2 := by norm_num
      exact (Real.lt_sqrt (by positivity)).mpr hsq
    have hsumm : Summable (fun g : ℕ => 8 * (((5 : ℝ) / 4) / Real.sqrt 2) ^ g) :=
      (summable_geometric_of_lt_one (by positivity) hratio).mul_left 8
    exact mul_le_mul_of_nonneg_right (hsumm.sum_le_tsum _ (fun _ _ => by positivity))
      (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_total 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))),
    mul_pow, Real.sq_sqrt (by unfold fourierConstant; positivity),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  exact hsq

end
end PolydiscLean
