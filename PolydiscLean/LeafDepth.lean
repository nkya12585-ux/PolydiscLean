import PolydiscLean.PathMoment
namespace PolydiscLean
open Finset

theorem leaf_side {B K i j h : ℕ} {t x : ℝ} (hb : 0 < B) (ht : 1 < t/2 * B)
    (hx : 0 ≤ x) (hi : i < 2^K) (hh : h < K)
    (hj : t/2 ≤ x * freq B K 0 j) (hl : x * (pathFreq B K i h : ℝ) < 1) :
    i / 2^(K-(h+1)) ≤ j / 2^(K-(h+1)) := by
  by_contra! hn
  have he : h+1+(K-(h+1)) = K := by omega
  have hd : i / 2^(K-(h+1)) < 2^(h+1) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,he]
    exact hi
  have hc := cross_rank hn hd
  rw [he] at hc
  have hf : freq B K 0 j * B ≤ B ^ pathRank K i h := by
    simp only [freq,← pow_succ,pathRank,min_eq_left (show h+1 ≤ K from hh),Nat.sub_eq_zero_of_le (show h+1 ≤ K from hh),add_zero]
    exact Nat.pow_le_pow_right hb hc
  have hf' : (freq B K 0 j : ℝ) * B ≤ (pathFreq B K i h : ℝ) := by
    unfold pathFreq
    exact_mod_cast hf
  exact ht.not_ge ((mul_le_mul_of_nonneg_right hj (by positivity : (0:ℝ) ≤ B)).trans
    (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hf' hx).trans hl.le))

theorem leaf_depth {B K : ℕ} {t x y : ℝ} (hb : 0 < B) (ht : 1 < t/2 * B)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (S : Finset ℕ) (hs : S ⊆ range (2^K))
    (hv : ∀ j ∈ S, t/2 ≤ x * freq B K 0 j ∧ t/2 ≤ y * revFreq B K 0 j) :
    ∃ h ≤ K, S.card ≤ 2^(K-h) ∧ ∀ i ∈ S, h < K →
      1 ≤ x * (pathFreq B K i h : ℝ) ∨ 1 ≤ y * (pathFreq B K (2^K-1-i) h : ℝ) := by
  let T := (range (K+1)).filter (fun h => S.card ≤ 2^(K-h))
  have ht0 : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by simpa using card_le_card hs⟩⟩
  let h := T.max' ht0
  obtain ⟨hh,hc⟩ := mem_filter.mp (T.max'_mem ht0)
  refine ⟨h,Nat.le_of_lt_succ (mem_range.mp hh),hc,?_⟩
  intro i hi hk
  by_contra! hn
  let m := 2^(K-(h+1))
  have hm : 0 < m := by unfold m; positivity
  have he : 2^K = 2^(h+1)*m := by unfold m; rw [← pow_add,show h+1+(K-(h+1)) = K by omega]
  have bd (j) (hj : j ∈ S) : j < 2^(h+1)*m := he ▸ mem_range.mp (hs hj)
  have sub : S ⊆ Ico (i/m*m) ((i/m+1)*m) := by
    intro j hj
    have hl : i/m ≤ j/m := leaf_side hb ht hx (mem_range.mp (hs hi)) hk (hv j hj).1 hn.1
    have hr : (2^K-1-i)/m ≤ (2^K-1-j)/m :=
      leaf_side hb ht hy (by have := mem_range.mp (hs hi); omega) hk (hv j hj).2 hn.2
    rw [he,reflection hm (bd i hi),reflection hm (bd j hj)] at hr
    have := (Nat.div_lt_iff_lt_mul hm).mpr (bd j hj)
    exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hm).mp hl,(Nat.div_lt_iff_lt_mul hm).mp (by omega)⟩
  have hn' : h+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), by
    have := card_le_card sub
    rw [Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left] at this
    exact this⟩
  exact (Nat.lt_succ_self h).not_ge (le_max' T _ hn')

end PolydiscLean

