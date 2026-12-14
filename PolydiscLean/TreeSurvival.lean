import PolydiscLean.TreeBand
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

def treeSurvival : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 - (1 - treeSurvival n / 2)^2

theorem treeSurvival_range (n : ℕ) :
    0 ≤ treeSurvival n ∧ treeSurvival n ≤ 1 ∧ treeSurvival n ≤ 4 / (n+4 : ℝ) := by
  induction n with
  | zero => norm_num [treeSurvival]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    rw [treeSurvival,Nat.cast_succ]
    refine ⟨by nlinarith,by nlinarith [sq_nonneg (1-treeSurvival n/2)],?_⟩
    have h3 : 4 / (n+4 : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    refine le_trans (b := 1 - (1 - 4 / (n+4 : ℝ) / 2)^2) (by nlinarith) ?_
    field_simp
    nlinarith

def treeJoin (x y : ℝ) := 1 - (1-x)*(1-y)

theorem treeJoin_range {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    treeJoin x y ∈ Set.Icc (0:ℝ) 1 ∧ x ≤ treeJoin x y ∧ y ≤ treeJoin x y := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  unfold treeJoin
  exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith,by nlinarith⟩

def treeEvent (F : ℕ → ℕ → Torus2 → ℝ) : ℕ → ℕ → ℕ → Torus2 → ℝ
  | 0, _, _, _ => 1
  | r+1, d, i, z =>
    treeJoin (F (d+1) (2*i) z * treeEvent F r (d+1) (2*i) z)
      (F (d+1) (2*i+1) z * treeEvent F r (d+1) (2*i+1) z)

variable {F : ℕ → ℕ → Torus2 → ℝ}

theorem treeEvent_range (hF : ∀ d i z, F d i z ∈ Set.Icc (0:ℝ) 1)
    (r d i : ℕ) (z : Torus2) : treeEvent F r d i z ∈ Set.Icc (0:ℝ) 1 := by
  induction r generalizing d i with
  | zero => simp [treeEvent]
  | succ r ih =>
    have h (j) : F (d+1) j z * treeEvent F r (d+1) j z ∈ Set.Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (hF _ _ _).1 (ih _ _).1,mul_le_one₀ (hF _ _ _).2 (ih _ _).1 (ih _ _).2⟩
    exact (treeJoin_range (h _) (h _)).1

theorem treeEvent_step (hF : ∀ d i z, F d i z ∈ Set.Icc (0:ℝ) 1)
    (r d i : ℕ) (z : Torus2) :
    F (d+1) i z * treeEvent F r (d+1) i z ≤ treeEvent F (r+1) d (i/2) z := by
  rw [treeEvent]
  have h (j) : F (d+1) j z * treeEvent F r (d+1) j z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hF _ _ _).1 (treeEvent_range hF _ _ _ _).1,
      mul_le_one₀ (hF _ _ _).2 (treeEvent_range hF _ _ _ _).1 (treeEvent_range hF _ _ _ _).2⟩
  have ht := treeJoin_range (h (2*(i/2))) (h (2*(i/2)+1))
  rcases show 2*(i/2) = i ∨ 2*(i/2)+1 = i by omega with he|he
  · exact (congrArg (fun j => F (d+1) j z * treeEvent F r (d+1) j z) he).symm.trans_le ht.2.1
  · simpa only [he] using ht.2.2

theorem treeEvent_path (hF : ∀ d i z, F d i z ∈ Set.Icc (0:ℝ) 1)
    (r d i : ℕ) (z : Torus2) :
    (∏ j ∈ range d, F (j+1) (i/2^(d-(j+1))) z) * treeEvent F r d i z ≤
      treeEvent F (r+d) 0 (i/2^d) z := by
  induction d generalizing r i with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ,Nat.sub_self,pow_zero,Nat.div_one,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (treeEvent_step hF r d i z)
      (prod_nonneg fun _ _ => (hF _ _ _).1)) ?_
    have he : (∏ j ∈ range d, F (j+1) (i/2^(d+1-(j+1))) z) =
        ∏ j ∈ range d, F (j+1) (i/2/2^(d-(j+1))) z := by
      apply prod_congr rfl
      intro j hj
      have := mem_range.mp hj
      rw [show d+1-(j+1) = d-(j+1)+1 by omega,pow_succ',Nat.div_div_eq_div_mul]
    rw [he,show r+d.succ = r+1+d by omega,pow_succ' 2 d,← Nat.div_div_eq_div_mul]
    exact ih (r+1) (i/2)

end
end PolydiscLean
