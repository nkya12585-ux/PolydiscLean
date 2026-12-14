import PolydiscLean.PackEstimate
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def OpenSide (I : Set Circle1) (z : ℂ) :=
  ∃ (a t x r : ℝ), 0 < t ∧ t ≤ 1 ∧ (I = circleArc a t ∨ (t = 1 ∧ I = univ)) ∧
    (x : Circle1) ∈ I ∧ r ∈ Icc (1-t) 1 ∧ z = (r:ℂ)*boundaryPoint x

def sideProduct {d : ℕ} (I : Fin d → Set Circle1) : Set (Torus d) := {x | ∀ j, x j ∈ I j}

def openTent {d : ℕ} (Ω : Set (Torus d)) : Set (Fin d → ℂ) :=
  {w | ∃ I : Fin d → Set Circle1, sideProduct I ⊆ Ω ∧ ∀ j, OpenSide (I j) (w j)}

theorem openSide_lift {I : Set Circle1} {z : ℂ} (h : OpenSide I z) :
    ∃ a t x : ℝ, circleArc a t ⊆ I ∧ x ∈ Ioo (a-t/2) (a+t/2) ∧
      1-‖z‖ ≤ t ∧ z = (‖z‖:ℂ)*boundaryPoint x := by
  obtain ⟨a,t,x,r,ht,ht',hi,hx,hr,rfl⟩ := h
  have hn : ‖(r:ℂ)*boundaryPoint x‖ = r := by
    rw [norm_mul,norm_boundaryPoint,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((sub_nonneg.mpr ht').trans hr.1)]
  rw [hn]
  rcases hi with rfl|⟨rfl,rfl⟩
  · obtain ⟨y,hy,he⟩ := hx
    exact ⟨a,t,y,Subset.rfl,hy,by linarith [hr.1],by rw [he]⟩
  · exact ⟨x,1,x,subset_univ _,⟨by linarith,by linarith⟩,by linarith [hr.1],rfl⟩

theorem openSide_subarc {I : Set Circle1} {z : ℂ} (h : OpenSide I z) (hz : ‖z‖ < 1) :
    ∃ b : ℝ, circleArc b ((1-‖z‖)/2) ⊆ I ∧
      ∀ y ∈ circleArc b ((1-‖z‖)/2), ‖boundaryPoint y - z‖ ≤ 5*(1-‖z‖) := by
  obtain ⟨a,t,x,hi,⟨hx,hx'⟩,ht,he⟩ := openSide_lift h
  let s := 1-‖z‖
  have hs : 0 < s := sub_pos.mpr hz
  have hs' : s ≤ 1 := sub_le_self _ (norm_nonneg _)
  have hb : ∃ b, Ioo (b-s/2/2) (b+s/2/2) ⊆ Ioo (a-t/2) (a+t/2) ∩ Ioo (x-s/2) (x+s/2) := by
    change s ≤ t at ht
    by_cases hl : x ≤ a
    · refine ⟨x+s/4,fun y hy => ?_⟩
      obtain ⟨hy,hy'⟩ := hy
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
    · refine ⟨x-s/4,fun y hy => ?_⟩
      obtain ⟨hy,hy'⟩ := hy
      exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,(image_mono (fun y hy => (hb hy).1)).trans hi,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hm : z ∈ discWindow y s := by
    refine ⟨((x:Circle1),‖z‖),⟨⟨x,?_,rfl⟩,?_⟩,he.symm⟩
    · change x ∈ Icc (y-min (1*s) 1/2) (y+min (1*s) 1/2)
      rw [one_mul,min_eq_left hs']
      obtain ⟨hl,hu⟩ := (hb hy).2
      constructor <;> linarith
    · change ‖z‖ ∈ Icc (1-s) 1
      exact ⟨by unfold s; linarith,hz.le⟩
  rw [norm_sub_rev]
  exact (discWindow_chord hs' hm).trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.pi_lt_four]) hs.le)

end
end PolydiscLean
