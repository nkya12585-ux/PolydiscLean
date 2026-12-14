import PolydiscLean.TerminalEmbedding
open MeasureTheory Filter Finset
namespace PolydiscLean
noncomputable section

theorem positive_preorder (d r i : ℕ) : 0 < preorder (d+1) r i := by rw [preorder]; omega

theorem pathRank_pos (K i j : ℕ) : 0 < pathRank K i j := by
  unfold pathRank
  dsimp only
  by_cases h : K ≤ j
  · omega
  rw [min_eq_left (by omega : j+1 ≤ K)]
  exact Nat.add_pos_left (positive_preorder _ _ _) _

theorem path_ge_base {B : ℕ} (hb : 1 ≤ B) (K i j : ℕ) :
    (B : ℝ) ≤ pathFreq B K i j := by
  have h : B ≤ B^pathRank K i j := by
    simpa using Nat.pow_le_pow_right hb (show 1 ≤ pathRank K i j from pathRank_pos K i j)
  unfold pathFreq
  exact_mod_cast h

namespace PhaseData
variable (H : PhaseData)

def loss (B K i k : ℕ) := ∑ j ∈ range k, H.A / pathFreq B K i j

def radius (B K i : ℕ) (t : ℝ) (k : ℕ) :=
  Real.exp (-t / freq B K 0 i - H.loss B K i K + H.loss B K i k)

theorem radius_last (B K i : ℕ) (t : ℝ) :
    H.radius B K i t K = treeRadius t (freq B K 0 i) := by
  rw [radius,sub_add_cancel,treeRadius]

theorem radius_step (B K i : ℕ) (t : ℝ) (k : ℕ) :
    H.radius B K i t (k+1) * Real.exp (-H.A / pathFreq B K i k) = H.radius B K i t k := by
  rw [radius,radius,← Real.exp_add]
  unfold loss
  rw [sum_range_succ]
  congr 1
  ring

theorem radius_le {B K k : ℕ} (hb : 1 ≤ B) (hk : k ≤ K) (i : ℕ) (t : ℝ) :
    H.radius B K i t k ≤ treeRadius t (freq B K 0 i) := by
  have h : H.loss B K i k ≤ H.loss B K i K := by
    refine sum_le_sum_of_subset_of_nonneg (range_mono hk) ?_
    intro j _ _
    exact div_nonneg H.pos.le (by exact_mod_cast (path_pos hb K i j).le)
  unfold radius treeRadius
  exact Real.exp_le_exp.mpr (by linarith)

theorem radius_lower (K : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1/4) :
    ∀ᶠ B : ℕ in atTop, ∀ i k, 3/4 < H.radius B K i t k := by
  let δ := 1/4 - t
  have hd : 0 < δ := sub_pos.mpr ht'
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (K*H.A/δ))]
    with B hb hB
  intro i k
  have hb' : (0:ℝ) < B := by exact_mod_cast (show 0 < B from hb)
  have hL : H.loss B K i K < δ := by
    refine lt_of_le_of_lt (b := ∑ _ ∈ range K, H.A / B) (sum_le_sum fun j _ =>
      div_le_div_of_nonneg_left H.pos.le hb' (path_ge_base hb K i j)) ?_
    rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ hb']
    exact ((div_lt_iff₀ hd).mp hB).trans_eq (mul_comm _ _)
  have hL' : 0 ≤ H.loss B K i k :=
    sum_nonneg fun j _ => div_nonneg H.pos.le (by exact_mod_cast (path_pos hb K i j).le)
  have hm : (1:ℝ) ≤ freq B K 0 i := by
    exact_mod_cast (show 1 ≤ freq B K 0 i from Nat.one_le_pow _ _ hb)
  have he : t / (freq B K 0 i : ℝ) ≤ t := div_le_self ht.le hm
  unfold radius
  refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
  unfold δ at hL
  rw [neg_div]
  linarith

end PhaseData
end
end PolydiscLean

