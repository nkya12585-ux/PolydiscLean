import PolydiscLean.SchDesc
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

theorem schDesc_cover {z : ℂ} (hz : ‖z‖ < 1) {i : DyadicIndex} (hi : z ∈ dyadicDisc i) :
    ∃ (n : ℕ) (k : Fin (2^n)), z ∈ schDiscCell (schDesc i n k) := by
  obtain ⟨⟨x,r⟩,⟨hx,hr⟩,he⟩ := hi
  change r ∈ Icc (1-scaleWidth i.1) 1 at hr
  have h0 : 0 ≤ r := (sub_nonneg.mpr (scaleWidth_le_one _)).trans hr.1
  have hn : ‖z‖ = r := by
    rw [← he]
    change ‖(r:ℂ)*boundaryPoint x‖ = r
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0,
      show ‖boundaryPoint x‖ = 1 from Circle.norm_coe _,mul_one]
  have hw := scaleWidth_pos i.1
  obtain ⟨n,h₁,h₂⟩ := mesh_bounds (div_pos (sub_pos.mpr hz) hw)
    ((div_le_one hw).mpr (by linarith [hr.1]))
  obtain ⟨k,hk⟩ := schDesc_base i n hx
  have ha := (div_le_iff₀ hw).mp h₁
  have hb := (lt_div_iff₀ hw).mp (show scaleWidth n / 2 < (1-‖z‖)/scaleWidth i.1 by
    unfold scaleWidth at h₂ ⊢; linarith)
  refine ⟨n,k,⟨(x,r),⟨hk,?_,hr.2⟩,he⟩,?_⟩
  · change 1 - scaleWidth (schDesc i n k).1 ≤ r
    rw [schDesc_width,mul_comm]
    exact sub_le_comm.mp (by rwa [← hn])
  · have he' : scaleWidth ((schDesc i n k).1 + 1) =
        scaleWidth (schDesc i n k).1 / 2 := by unfold scaleWidth; rw [pow_succ]; ring
    rw [he',schDesc_width,mul_comm,← div_mul_eq_mul_div]
    exact hb

variable {d : ℕ}

abbrev SchOffset (h : Fin d → ℕ) := ∀ j, Fin (2^(h j))

def schChild (R : SchIndex d) (h : Fin d → ℕ) (k : SchOffset h) : SchIndex d :=
  fun j => schDesc (R j) (h j) (k j)

theorem schChild_injective (h : Fin d → ℕ) :
    Function.Injective (fun t : SchIndex d × SchOffset h => schChild t.1 h t.2) := by
  intro t u he
  have h₁ (j : Fin d) : (t.1 j,t.2 j) = (u.1 j,u.2 j) :=
    schDesc_injective (h j) (congrFun he j)
  exact Prod.ext (funext fun j => congrArg Prod.fst (h₁ j)) (funext fun j => congrArg Prod.snd (h₁ j))

theorem schChild_cover (R : SchIndex d) :
    schBox R ∩ polydisc d ⊆ ⋃ (h : Fin d → ℕ) (k : SchOffset h), schCell (schChild R h k) := by
  rintro w ⟨hw,hp⟩
  choose h k hk using fun j => schDesc_cover (hp j) (hw j)
  exact mem_iUnion₂.mpr ⟨h,k,hk⟩

def schFactor (h : Fin d → ℕ) := (2:ℝ≥0∞) ^ (∑ j, h j)

theorem schOffset_card (h : Fin d → ℕ) :
    (Fintype.card (SchOffset h) : ℝ≥0∞) = schFactor h := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin,Finset.prod_pow_eq_pow_sum,schFactor]
  push_cast <;> rfl

theorem schChild_volume (R : SchIndex d) (h : Fin d → ℕ) (k : SchOffset h) :
    ENNReal.ofReal (schVolume (schChild R h k)) =
    ENNReal.ofReal (schVolume R) * (schFactor h)⁻¹ := by
  unfold schVolume schChild
  simp_rw [schDesc_width]
  rw [Finset.prod_mul_distrib,ENNReal.ofReal_mul
    (Finset.prod_nonneg fun _ _ => (scaleWidth_pos _).le)]
  congr 1
  unfold scaleWidth schFactor
  rw [Finset.prod_pow_eq_pow_sum,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.inv_pow]
  norm_num

end
end PolydiscLean

