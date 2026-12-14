import PolydiscLean.LocalInput
import Mathlib.Data.Int.Interval
open Finset Metric MeasureTheory
open scoped ENNReal
namespace PolydiscLean

theorem floor_near {x y h : ℝ} (hh : 0 < h) {n : ℕ} (hn : |x-y| ≤ n*h) :
    ⌊y/h⌋ - (n:ℤ) ≤ ⌊x/h⌋ ∧ ⌊x/h⌋ ≤ ⌊y/h⌋ + (n:ℤ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  have h₁ : y/h - n ≤ x/h := by
    rw [sub_le_iff_le_add, ← show (x+(n:ℝ)*h)/h = x/h+n by field_simp]
    exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
  have h₂ : x/h ≤ y/h + n := by
    rw [← show (y+(n:ℝ)*h)/h = y/h+n by field_simp]
    exact (div_le_div_iff_of_pos_right hh).mpr (by linarith)
  constructor
  · have k := Int.floor_mono h₁
    simpa using k
  · have k := Int.floor_mono h₂
    simpa using k

theorem mesh_overlap_bound {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (center : ι → ℂ) (w : ℂ) {t : ℝ} (ht : 0 < t)
    (hnear : ∀ i ∈ S, w ∈ ball (center i) (t/8))
    (hinj : Set.InjOn (fun i => (⌊(center i).re/(t/64)⌋,⌊(center i).im/(t/64)⌋)) (↑S : Set ι)) :
    S.card ≤ 289 := by
  let x := ⌊w.re/(t/64)⌋
  let y := ⌊w.im/(t/64)⌋
  let f := fun i => (⌊(center i).re/(t/64)⌋,⌊(center i).im/(t/64)⌋)
  have e : S.image f ⊆ (Icc (x-8) (x+8)).product (Icc (y-8) (y+8)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hn := mem_ball.mp (hnear i hi)
    rw [dist_eq_norm,norm_sub_rev] at hn
    have h₁ : |(center i).re-w.re| ≤ (8:ℕ)*(t/64) := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (by push_cast; linarith)
    have h₂ : |(center i).im-w.im| ≤ (8:ℕ)*(t/64) := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (by push_cast; linarith)
    exact mem_product.mpr ⟨mem_Icc.mpr (floor_near (by positivity) h₁),
      mem_Icc.mpr (floor_near (by positivity) h₂)⟩
  calc
    S.card = (S.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ ((Icc (x-8) (x+8)).product (Icc (y-8) (y+8))).card := card_le_card e
    _ = 289 := by
      rw [Finset.product_eq_sprod, card_product,Int.card_Icc,Int.card_Icc]
      have hx : x+8+1-(x-8)=17 := by omega
      have hy : y+8+1-(y-8)=17 := by omega
      rw [hx,hy] <;> decide
noncomputable def meshLabel (t : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re/(t/64)⌋,⌊z.im/(t/64)⌋)

theorem dyadic_mesh_overlap {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (scale : ι → ℕ) (center : ι → ℂ) (w : ℂ)
    (hband : ∀ i ∈ S, let t := (2:ℝ)⁻¹^(scale i)
      t/2 < 1-‖center i‖ ∧ 1-‖center i‖ ≤ t)
    (hnear : ∀ i ∈ S, w ∈ ball (center i) (((2:ℝ)⁻¹^(scale i))/8))
    (hinj : ∀ n, Set.InjOn (fun i => meshLabel ((2:ℝ)⁻¹^n) (center i))
      (↑(S.filter (fun i => scale i = n)) : Set ι)) :
    S.card ≤ 867 := by
  by_cases he : S.Nonempty
  · obtain ⟨i,hi⟩ := he
    let n := scale i
    let T := Icc (n-1) (n+1)
    have hT (j) (hj : j ∈ S) : scale j ∈ T := by
      obtain ⟨l,r⟩ := dyadic_two_scales (cell_band (hband i hi) (hnear i hi))
        (cell_band (hband j hj) (hnear j hj))
      exact mem_Icc.mpr ⟨by omega,r⟩
    have f (k : ℕ) : (S.filter (fun j => scale j = k)).card ≤ 289 := by
      apply mesh_overlap_bound _ center w (t := (2:ℝ)⁻¹^k) (by positivity) _ (hinj k)
      intro j hj
      obtain ⟨hj,e⟩ := mem_filter.mp hj
      simpa only [e] using hnear j hj
    rw [card_eq_sum_card_fiberwise hT]
    refine (sum_le_sum (fun k _ => f k)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have cardT : T.card ≤ 3 := by
      change (Icc (n-1) (n+1)).card ≤ 3
      rw [Nat.card_Icc]
      omega
    exact Nat.mul_le_mul_right 289 cardT
  · simp [not_nonempty_iff_eq_empty.mp he]
theorem mesh_local_energy {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (scale : ι → ℕ) (center : ι → ℂ) (U : Set ℂ) (μ : Measure ℂ)
    (hband : ∀ i ∈ S, let t := (2:ℝ)⁻¹^(scale i)
      t/2 < 1-‖center i‖ ∧ 1-‖center i‖ ≤ t)
    (hinj : ∀ n, Set.InjOn (fun i => meshLabel ((2:ℝ)⁻¹^n) (center i))
      (↑(S.filter (fun i => scale i = n)) : Set ι))
    (hU : MeasurableSet U)
    (hsub : ∀ i ∈ S, ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8) ⊆ U)
    {F : ℂ → ℝ≥0∞} (hf : Measurable F) :
    (∑ i ∈ S, ∫⁻ z in ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8), F z ∂μ) ≤
      867 * ∫⁻ z in U, F z ∂μ := by
  classical
  apply local_input_energy μ S _ U 867 (fun _ _ => measurableSet_ball) hU hsub _ hf
  intro w
  refine dyadic_mesh_overlap _ scale center w (fun i hi => hband i (mem_filter.mp hi).1)
    (fun i hi => (mem_filter.mp hi).2) ?_
  intro n x hx y hy e
  have fx : x ∈ S ∧ scale x = n := by
    have q : x ∈ (S.filter (fun i => w ∈ ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8))).filter
        (fun i => scale i = n) := hx
    exact ⟨(mem_filter.mp (mem_filter.mp q).1).1,(mem_filter.mp q).2⟩
  have fy : y ∈ S ∧ scale y = n := by
    have q : y ∈ (S.filter (fun i => w ∈ ball (center i) (((2:ℝ)⁻¹ ^ scale i)/8))).filter
        (fun i => scale i = n) := hy
    exact ⟨(mem_filter.mp (mem_filter.mp q).1).1,(mem_filter.mp q).2⟩
  exact hinj n (mem_filter.mpr fx) (mem_filter.mpr fy) e
end PolydiscLean






