import PolydiscLean.RectangleCollar
import PolydiscLean.WindowCover

open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

abbrev DyadicIndex := Σ n : ℕ, Fin (2^n)

def dyadicBase (i : DyadicIndex) : Set Circle1 :=
  ((↑) : ℝ → Circle1) '' dyadicArcLift i.1 i.2.val

def dyadicDisc (i : DyadicIndex) : Set ℂ :=
  (fun z : Circle1 × ℝ => (z.2 : ℂ) * boundaryPoint z.1) ''
    (dyadicBase i ×ˢ Icc (1 - scaleWidth i.1) 1)

def dyadicCenter (i : DyadicIndex) : ℝ := (i.2.val : ℝ)*scaleWidth i.1 + scaleWidth i.1/2

theorem dyadicDisc_subset (i : DyadicIndex) :
    dyadicDisc i ⊆ discWindow (dyadicCenter i) (scaleWidth i.1) := by
  apply image_mono
  refine prod_mono ?_ (Subset.refl _)
  apply image_mono
  intro x hx
  simp only [one_mul, min_eq_left (scaleWidth_le_one _), dyadicCenter]
  simp only [dyadicArcLift, mem_Ico, Int.cast_add, Int.cast_natCast, Int.cast_one] at hx
  unfold scaleWidth
  constructor <;> linarith [hx.1,hx.2]

theorem dyadicBase_normalize (n : ℕ) (k : ℤ) :
    ∃ i : DyadicIndex, i.1 = n ∧
      ((↑) : ℝ → Circle1) '' dyadicArcLift n k ⊆ dyadicBase i := by
  let m : ℤ := 2^n
  have hm : 0 < m := by unfold m; positivity
  have h0 := Int.emod_nonneg k hm.ne'
  have h1 := Int.emod_lt_of_pos k hm
  let r := (k % m).toNat
  have hr : (r : ℤ) = k % m := Int.toNat_of_nonneg h0
  have hr' : r < 2^n := by
    have e : (r : ℤ) < 2^n := hr.trans_lt h1
    exact_mod_cast e
  let q := k / m
  have he : (k : ℝ) = (r : ℝ) + (2 : ℝ)^n * (q : ℝ) := by
    have e : k = (r : ℤ) + 2^n*q := by rw [hr]; exact (Int.emod_add_mul_ediv k m).symm
    exact_mod_cast e
  have hd : (k : ℝ) * (2:ℝ)⁻¹^n = (r : ℝ)*(2:ℝ)⁻¹^n + q := by
    rw [he, inv_pow]
    field_simp
  refine ⟨⟨n,⟨r,hr'⟩⟩,rfl,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x-(q:ℝ),?_,?_⟩
  · simp only [dyadicArcLift, mem_Ico, Int.cast_add, Int.cast_natCast, Int.cast_one] at hx ⊢
    constructor <;> linarith [hx.1,hx.2]
  · have h := circle_shift (x-(q:ℝ)) q
    rwa [sub_add_cancel,eq_comm] at h

theorem discWindow_dyadic_cover (a : ℝ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ I : Fin 3 → DyadicIndex, (∀ j, t ≤ scaleWidth (I j).1 ∧ scaleWidth (I j).1 < 2*t) ∧
      discWindow a t ⊆ ⋃ j, dyadicDisc (I j) := by
  obtain ⟨n,hn,hn',k,hk⟩ := dyadic_cover (l := a-t/2) ht ht1
  choose I hi hsub using fun j : Fin 3 => dyadicBase_normalize n (k+j.val)
  refine ⟨I,fun j => by rw [hi]; exact ⟨hn,hn'⟩,?_⟩
  rintro _ ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hx
  simp only [one_mul,min_eq_left ht1] at hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hk (show y ∈ Icc (a-t/2) (a-t/2+t) from
    ⟨hy.1,by linarith [hy.2]⟩))
  refine mem_iUnion.mpr ⟨j, ⟨((y : Circle1),r),⟨hsub j ⟨y,hj,rfl⟩,?_,hr.2⟩,rfl⟩⟩
  rw [hi]
  exact (sub_le_sub_left hn 1).trans hr.1

end
end PolydiscLean
