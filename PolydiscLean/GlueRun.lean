import PolydiscLean.GlueState
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section
namespace GlueState

theorem advance (s : GlueState) (n : ℕ) : ∃ v, Move s v n := by
  obtain ⟨r,hr,hu⟩ := glueStrip_small s.cont s.vanish
  let t := min (s.t/4) (r/2)
  have ht : 0 < t := lt_min (div_pos s.pos (by norm_num)) (half_pos hr)
  have ht' : t ≤ s.t/4 := min_le_left _ _
  have ht'' : t ≤ 1/2 := by linarith [s.small]
  have hj := glueStrip_valid ht ht''
  have h (x) (hx : x ∈ glueStrip t) : ‖s.p (pairPoint x)‖ ≤ 1/4 :=
    hu x (by linarith [(glueStrip_dist ht ht'' hx).2,show t ≤ r/2 from min_le_right _ _])
  obtain ⟨K,hK⟩ := exists_nat_gt (((n:ℝ)+1)/t)
  obtain ⟨D⟩ := discProcess_exists K
  obtain ⟨q,hq,h0,hb,ho,hm,he⟩ := pairInsert_unit D s.poly s.range hj h (half_pos s.tol)
  obtain ⟨δ,R,hd,hR,hs⟩ := glueSafe_exists (hq.diff.continuous.comp pairPoint_cont)
    hb D.χ.continuous
  let v : GlueState := ⟨q,hq,hb,fun w hw => (h0 w hw).trans (s.fixed w hw),t,ht,ht'',K,D,
    min δ (s.δ/2),R,lt_min hd (half_pos s.tol),hR,
    fun x y hy => hs x y (hy.trans (min_le_left _ _))⟩
  have hmass := glueStrip_mass ht (by linarith : t ≤ 1)
  rw [hmass] at hm he
  refine ⟨v,⟨ht',?_,min_le_right _ _,ho,hm,he⟩⟩
  change (n:ℝ)+1 ≤ t*K
  linarith [(div_lt_iff₀ ht).mp hK]

end GlueState

structure GlueRun where
  step : ℕ → GlueState
  move : ∀ n, GlueState.Move (step n) (step (n+1)) n

theorem glueRun_exists : Nonempty GlueRun := by
  obtain ⟨s⟩ := GlueState.initial
  choose advanceFn hn using GlueState.advance
  let f : ℕ → GlueState := Nat.rec s fun n v => advanceFn v n
  exact ⟨⟨f,fun n => hn (f n) n⟩⟩

namespace GlueRun
variable (G : GlueRun)

theorem width_anti : Antitone (fun n => (G.step n).t) :=
  antitone_nat_of_succ_le fun n => by
    change (G.step (n+1)).t ≤ (G.step n).t
    linarith [(G.move n).shrink,(G.step n).pos]

theorem disjoint {m n : ℕ} (hmn : m < n) :
    Disjoint (G.step m).J (G.step n).J := by
  refine Set.disjoint_left.mpr fun x hm hn => ?_
  have h1 := (glueStrip_dist (G.step m).pos (G.step m).small hm).1
  have h2 := (glueStrip_dist (G.step n).pos (G.step n).small hn).2
  have hh : (G.step n).t ≤ (G.step (m+1)).t := G.width_anti hmn
  linarith [(G.move m).shrink]

theorem tol_bound (n : ℕ) : (G.step n).δ ≤ (1/2:ℝ)^n * (G.step 0).δ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; linarith [(G.move n).budget]

theorem width_bound (n : ℕ) : (G.step n).t ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => rw [pow_zero]; linarith [(G.step 0).small]
  | succ n ih => rw [pow_succ]; linarith [(G.move n).shrink,(G.step n).pos]

end GlueRun
end
end PolydiscLean
