import PolydiscLean.ExpandedArc
import Mathlib.Algebra.Order.Floor.Ring

namespace PolydiscLean
open Set

theorem adjacent_windows {a t s : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s) :
    ∃ j : ℤ, Icc a (a+t) ⊆
      Ico ((j:ℝ)*s) ((j+1:ℝ)*s) ∪ Ico ((j+1:ℝ)*s) ((j+2:ℝ)*s) := by
  let j := ⌊a/s⌋
  have h₁ : (j:ℝ)*s ≤ a := (le_div_iff₀ hs).mp (Int.floor_le _)
  have h₂ : a < ((j:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
  refine ⟨j,?_⟩
  intro x hx
  have hx₁ := hx.1
  have hx₂ := hx.2
  by_cases h : x < ((j:ℝ)+1)*s
  · exact Or.inl ⟨h₁.trans hx₁,h⟩
  · exact Or.inr ⟨le_of_not_gt h,by linarith⟩

theorem adjacent_windows_image {a t s : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t ≤ s) :
    ∃ j : ℤ, ((↑) : ℝ → Circle1) '' Icc a (a+t) ⊆
      ((↑) : ℝ → Circle1) '' Ico ((j:ℝ)*s) ((j+1:ℝ)*s) ∪
      ((↑) : ℝ → Circle1) '' Ico ((j+1:ℝ)*s) ((j+2:ℝ)*s) := by
  obtain ⟨j,hj⟩ := adjacent_windows hs ht hts (a := a)
  refine ⟨j,?_⟩
  rw [← image_union]
  exact image_mono hj
theorem floor_mesh_bounds (l : ℝ) {h : ℝ} (hh : 0 < h) :
    (⌊l/h⌋:ℝ)*h ≤ l ∧ l < ((⌊l/h⌋:ℝ)+1)*h :=
  ⟨(le_div_iff₀ hh).mp (Int.floor_le _), (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)⟩

theorem three_mesh_intervals {l t h : ℝ} (hh : 0 < h) (ht : t ≤ h) :
    ∃ k : ℤ, Icc l (l+t) ⊆ ⋃ j : Fin 3,
      Ico (((k+(j.val:ℤ)):ℝ)*h) (((k+(j.val:ℤ)+1):ℝ)*h) := by
  let k := ⌊l/h⌋
  obtain ⟨ha,hb⟩ := floor_mesh_bounds l hh
  refine ⟨k,?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := hx
  by_cases e : x < ((k:ℝ)+1)*h
  · exact mem_iUnion.mpr ⟨0,by simpa using And.intro (ha.trans hx₁) e⟩
  · refine mem_iUnion.mpr ⟨1,?_⟩
    push_cast
    exact ⟨le_of_not_gt e, by dsimp [k] at *; linarith⟩

noncomputable def dyadicArcLift (n : ℕ) (k : ℤ) : Set ℝ :=
  Ico ((k:ℝ)*(2:ℝ)⁻¹^n) (((k+1:ℤ):ℝ)*(2:ℝ)⁻¹^n)

theorem mesh_bounds {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℕ, t ≤ (2:ℝ)⁻¹^n ∧ (2:ℝ)⁻¹^n < 2*t := by
  classical
  have ex : ∃ n : ℕ, (2:ℝ)⁻¹^n < t := exists_pow_lt_of_lt_one ht (by norm_num)
  let m := Nat.find ex
  have hm : (2:ℝ)⁻¹^m < t := Nat.find_spec ex
  have h0 : m ≠ 0 := by
    intro h
    rw [h,pow_zero] at hm
    exact (not_lt_of_ge ht1) hm
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have h₁ : t ≤ (2:ℝ)⁻¹^n := le_of_not_gt (Nat.find_min ex (show n < m by omega))
  have h₂ : (2:ℝ)⁻¹^n < 2*t := by
    rw [hn,pow_succ] at hm
    linarith
  exact ⟨n,h₁,h₂⟩

theorem dyadic_cover {l t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ n : ℕ, t ≤ (2:ℝ)⁻¹^n ∧ (2:ℝ)⁻¹^n < 2*t ∧ ∃ k : ℤ,
      Icc l (l+t) ⊆ ⋃ j : Fin 3, dyadicArcLift n (k+j.val) := by
  obtain ⟨n,h₁,h₂⟩ := mesh_bounds ht ht1
  obtain ⟨k,hk⟩ := three_mesh_intervals (l := l) (ht.trans_le h₁) h₁
  refine ⟨n,h₁,h₂,k,?_⟩
  simpa only [dyadicArcLift, Int.cast_add, Int.cast_one] using hk
end PolydiscLean



