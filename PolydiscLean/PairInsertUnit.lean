import PolydiscLean.PairInsertFinite
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def insertBound := discBound + 2

theorem insertBound_pos : 0 < insertBound := by
  unfold insertBound
  linarith [discBound_pos]

set_option maxHeartbeats 600000 in
theorem pairInsert_unit {K : ℕ} (D : DiscProcess K) {p : DiscPoint → DiscPoint}
    (hp : PairPoly p) (hr : ∀ x, ‖p (pairPoint x)‖ < 1)
    {J : Set Torus2} (hj : PairStrip J) (h : ∀ x ∈ J, ‖p (pairPoint x)‖ ≤ 1/4)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q, PairPoly Q ∧ (∀ w, pairFixed w → Q w = p w) ∧ (∀ x, ‖Q (pairPoint x)‖ < 1) ∧
      (∀ x ∉ J, dist (Q (pairPoint x)) (p (pairPoint x)) < η) ∧
      haar2.real J / 10 ≤ stripMean J D.χ (Q ∘ pairPoint) ∧
      ∀ P, DiscUnit P → stripMean J (discSq P) (Q ∘ pairPoint) ≤ haar2.real J * insertBound := by
  classical
  obtain ⟨r,hr0,hr1,hh⟩ := prop_disc D
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (hp.diff.continuous.comp pairPoint_cont).norm.continuousOn
  obtain ⟨R,hR,hR'⟩ := exists_between (max_lt hr1 (hr z))
  have hR0 := hr0.trans (max_lt_iff.mp hR).1
  have hu (x) : ‖p (pairPoint x)‖ < R := (hz (mem_univ x)).trans_lt (max_lt_iff.mp hR).2
  obtain ⟨s,hs,hn⟩ := discNet hR0 hR' (by norm_num : (0:ℝ) < 1)
  let F : Option s → DiscPoint → ℝ
    | none => fun z => -D.χ z
    | some P => discSq P.val
  let b : Option s → ℝ
    | none => -(3/20)
    | some _ => discBound + 1/2
  have hf : ∀ i, Continuous (F i) := by
    rintro (_|P)
    · exact D.χ.continuous.neg
    · exact discSq_cont _
  have ht (x) (hx : x ∈ J) : ∃ f, DiscTrial R (p (pairPoint x)) f ∧
      ∀ i, discMean (F i) f < b i := by
    obtain ⟨f,hf',_,hm,hb,_⟩ := hh _ ((pi_norm_le_iff_of_nonneg (by norm_num)).mp (h x hx))
    refine ⟨f,⟨hf'.1,hf'.2.1,fun y => (hf'.2.2 y).trans (max_lt_iff.mp hR).1⟩,?_⟩
    rintro (_|P)
    · change (∫ y, -D.χ (f (boundaryPoint y)) ∂haar1) < -(3/20)
      rw [integral_neg]
      unfold discMean at hm
      linarith
    · exact lt_of_le_of_lt (hb P.val (hs _ P.property)) (lt_add_of_pos_right _ (by norm_num))
  obtain ⟨Q,hQ,h0,hq,ho,hm⟩ := pairInsert_finite hp hu hf hj ht
    (by norm_num : (0:ℝ) < 1/100) hη
  refine ⟨Q,hQ,h0,fun x => (hq x).trans hR',ho,?_,?_⟩
  · have hv := hm none
    simp only [stripMean,F,b,integral_neg] at hv
    unfold stripMean
    linarith [hj.pos]
  · intro P hP
    obtain ⟨T,hT,hc⟩ := hn P hP
    have hi := hm (some ⟨T,hT⟩)
    simp only [F,b] at hi
    let u := Q ∘ pairPoint
    have hv := hQ.diff.continuous.comp pairPoint_cont
    have ha (A) : Integrable (fun x => discSq A (u x)) haar2 :=
      compact_integrable ((discSq_cont A).comp hv)
    have he : (∫ x in J, discSq P (u x) ∂haar2) ≤
        ∫ x in J, discSq T (u x) + 1 ∂haar2 := by
      refine integral_mono (ha P).restrict ((ha T).restrict.add (integrable_const _)) fun x => ?_
      have hg := hc _ (hq x).le
      rw [Real.dist_eq,abs_lt] at hg
      change discSq P (Q (pairPoint x)) ≤ discSq T (Q (pairPoint x)) + 1
      linarith
    rw [integral_add (ha T).restrict (integrable_const _),setIntegral_const,smul_eq_mul,mul_one] at he
    change stripMean J (discSq P) u ≤ stripMean J (discSq T) u + haar2.real J at he
    unfold insertBound
    change stripMean J (discSq T) u ≤ _ at hi
    change stripMean J (discSq P) u ≤ _
    linarith [hj.pos]

end
end PolydiscLean
