import PolydiscLean.SchBoundary
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section

def schDesc (i : DyadicIndex) (n : ℕ) (k : Fin (2^n)) : DyadicIndex :=
  ⟨i.1+n,⟨i.2.val*2^n+k.val,by
    rw [pow_add]
    calc
      _ < (i.2.val+1)*2^n := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left k.isLt _
      _ ≤ _ := Nat.mul_le_mul_right _ i.2.isLt⟩⟩

theorem schDesc_injective (n : ℕ) :
    Function.Injective (fun t : DyadicIndex × Fin (2^n) => schDesc t.1 n t.2) := by
  rintro ⟨⟨a,i⟩,k⟩ ⟨⟨b,j⟩,l⟩ h
  have he := congrArg Sigma.fst h
  change a+n=b+n at he
  obtain rfl := Nat.add_right_cancel he
  have hf := congrArg (fun u : DyadicIndex => u.2.val) h
  change i.val * 2^n + k.val = j.val * 2^n + l.val at hf
  have h0 : 0 < (2:ℕ)^n := by positivity
  have he' := congrArg (fun x => x / 2^n) hf

  rw [Nat.mul_comm i.val,Nat.mul_comm j.val] at he'
  simp only [Nat.mul_add_div h0,Nat.div_eq_of_lt k.isLt,Nat.div_eq_of_lt l.isLt,add_zero] at he'
  have hij : i = j := Fin.ext he'
  subst j
  have hkl : k = l := Fin.ext (Nat.add_left_cancel hf)
  subst l
  rfl

theorem schDesc_width (i : DyadicIndex) (n : ℕ) (k : Fin (2^n)) :
    scaleWidth (schDesc i n k).1 = scaleWidth i.1 * scaleWidth n :=
  pow_add _ _ _

theorem schDesc_base (i : DyadicIndex) (n : ℕ) {x : Circle1} (hx : x ∈ dyadicBase i) :
    ∃ k : Fin (2^n), x ∈ dyadicBase (schDesc i n k) := by
  obtain ⟨a,ha,rfl⟩ := hx
  let b := (i.2.val:ℝ) * scaleWidth i.1
  have he : b ≤ a ∧ a < b + scaleWidth i.1 := by
    simp only [dyadicArcLift,mem_Ico, Int.cast_add,Int.cast_natCast,Int.cast_one] at ha
    unfold b scaleWidth
    exact ⟨ha.1,by linarith [ha.2]⟩
  let w := scaleWidth (i.1+n)
  have hw : 0 < w := scaleWidth_pos _
  have hmul : (2:ℝ)^n*w = scaleWidth i.1 := by
    unfold w scaleWidth
    rw [pow_add,inv_pow,inv_pow]
    field_simp
  let l := ⌊(a-b)/w⌋
  have h := floor_mesh_bounds (a-b) hw
  have h0 : 0 ≤ l := Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr he.1) hw.le)
  have h1 : (l:ℝ) < (2:ℝ)^n := by
    apply lt_of_mul_lt_mul_right _ hw.le
    change (l:ℝ)*w ≤ a-b ∧ a-b < ((l:ℝ)+1)*w at h
    linarith [he.2,h.1]
  have hl : (l.toNat:ℝ) = l := by exact_mod_cast Int.toNat_of_nonneg h0
  let k : Fin (2^n) := ⟨l.toNat,by exact_mod_cast (hl.trans_lt h1)⟩
  refine ⟨k,a,?_,rfl⟩
  simp only [dyadicArcLift,mem_Ico,schDesc,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  change ((i.2.val:ℝ)*2^n+k.val)*w ≤ a ∧ a < ((i.2.val:ℝ)*2^n+k.val+1)*w
  have hk : (k.val:ℝ) = l := hl
  rw [hk]
  have hb : (i.2.val:ℝ)*2^n*w = b := by rw [mul_assoc,hmul] <;> rfl
  change (l:ℝ)*w ≤ a-b ∧ a-b < ((l:ℝ)+1)*w at h
  constructor <;> linarith [h.1,h.2]

end
end PolydiscLean

