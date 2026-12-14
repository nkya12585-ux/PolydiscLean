import PolydiscLean.TheoremTwoAnalytic
open MeasureTheory Set Filter
open scoped ENNReal
namespace PolydiscLean
noncomputable section

abbrev SchIndex (d : ℕ) := Fin d → DyadicIndex

def schDiscCell (i : DyadicIndex) := {z ∈ dyadicDisc i | scaleWidth (i.1+1) < 1 - ‖z‖}

def schBox {d : ℕ} (R : SchIndex d) := {w : Fin d → ℂ | ∀ j, w j ∈ dyadicDisc (R j)}

def schCell {d : ℕ} (R : SchIndex d) := {w : Fin d → ℂ | ∀ j, w j ∈ schDiscCell (R j)}

def schVolume {d : ℕ} (R : SchIndex d) := ∏ j, scaleWidth (R j).1

def schRatio {d : ℕ} (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :=
  μ (schBox R) / ENNReal.ofReal (schVolume R)

def schCellRatio {d : ℕ} (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :=
  μ (schCell R) / ENNReal.ofReal (schVolume R)

theorem schVolume_pos {d : ℕ} (R : SchIndex d) : 0 < schVolume R :=
  Finset.prod_pos fun _ _ => scaleWidth_pos _

theorem schCell_le {d : ℕ} (μ : Measure (Fin d → ℂ)) (R : SchIndex d) :
    schCellRatio μ R ≤ schRatio μ R :=
  ENNReal.div_le_div_right (measure_mono (show schCell R ⊆ schBox R from fun _ hw j => (hw j).1)) _

theorem dyadic_level_cover (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) (hd : 1-‖z‖ ≤ scaleWidth n) :
    ∃ k : Fin (2^n), z ∈ dyadicDisc ⟨n,k⟩ := by
  let a := discAngle z
  let k := ⌊a / scaleWidth n⌋
  have h : a ∈ dyadicArcLift n k := by
    simpa [dyadicArcLift,k,scaleWidth] using floor_mesh_bounds a (scaleWidth_pos n)
  obtain ⟨⟨l,i⟩,hl,hi⟩ := dyadicBase_normalize n k
  change l = n at hl
  subst l
  exact ⟨i,(a,‖z‖),⟨hi ⟨a,h,rfl⟩,by change 1-scaleWidth n ≤ ‖z‖; linarith,hz⟩,
    disc_polar_reconstruction z⟩

def schStrip {d : ℕ} (j : Fin d) (n : ℕ) (k : Fin (2^n)) : SchIndex d :=
  fun i => if i = j then ⟨n,k⟩ else ⟨0,0⟩

theorem schStrip_volume {d : ℕ} (j : Fin d) (n : ℕ) (k : Fin (2^n)) :
    schVolume (schStrip j n k) = scaleWidth n := by
  unfold schVolume
  rw [Finset.prod_eq_single j]
  · simp [schStrip]
  · intro i _ h
    simp [schStrip,h,scaleWidth]
  · simp

theorem schStrip_cover {d : ℕ} (j : Fin d) (n : ℕ) :
    {w ∈ closedPolydisc d | ‖w j‖ = 1} ⊆ ⋃ k : Fin (2^n), schBox (schStrip j n k) := by
  rintro w ⟨hw,hj⟩
  obtain ⟨k,hk⟩ := dyadic_level_cover n (w j) (hw j) (by rw [hj,sub_self]; exact (scaleWidth_pos n).le)
  refine mem_iUnion.mpr ⟨k,fun i => ?_⟩
  by_cases e : i = j
  · subst i
    simpa [schStrip] using hk
  · obtain ⟨l,hl⟩ := dyadic_level_cover 0 (w i) (hw i) (by simp [scaleWidth,norm_nonneg])
    have he : l = 0 := by fin_cases l; rfl
    simpa [schStrip,e,he] using hl

theorem schBidisc_eq (μ : Measure (Fin 2 → ℂ)) (R : SchIndex 2) :
    schRatio μ R = dyadicRatio μ (R 0,R 1) := by
  have h : schBox R = dyadicBox (R 0,R 1) := by
    ext w
    exact Fin.forall_fin_two
  rw [schRatio,h,schVolume,Fin.prod_univ_two]
  rfl

end
end PolydiscLean

