import PolydiscLean.RectangleChain
import Mathlib.Analysis.Calculus.FDeriv.WithLp
open MeasureTheory Set
open scoped ENNReal
namespace PolydiscLean
noncomputable section
open Classical

variable {N : ℕ}

def ancestorVector (a t : Fin N → ℝ) (v : Fin N → ℂ) (i : Fin N) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun k => if arcAncestor a t i k then v k else 0)

def chainValue (a t : Fin N → ℝ) (q : ℝ) (v : Fin N → ℂ) (i : Fin N) : ℂ :=
  (‖v i‖ * ‖ancestorVector a t v i‖ ^ (q-1) : ℝ)

theorem ancestorVector_sq (a t : Fin N → ℝ) (v : Fin N → ℂ) (i : Fin N) :
    ‖ancestorVector a t v i‖ ^ 2 = ∑ k, if arcAncestor a t i k then ‖v k‖^2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : arcAncestor a t i k <;> simp [ancestorVector,h]

theorem chainValue_sq (a t : Fin N → ℝ) {q : ℝ} (hq : 1 ≤ q) (v : Fin N → ℂ) (i : Fin N) :
    ‖chainValue a t q v i‖ ^ 2 = ‖v i‖ ^ 2 * (‖ancestorVector a t v i‖ ^ 2) ^ (q-1) := by
  rw [chainValue,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]
  congr 1
  rw [← Real.rpow_natCast_mul (norm_nonneg _),← Real.rpow_mul_natCast (norm_nonneg _),mul_comm]

theorem chainValue_control {a t : Fin N → ℝ} {q : ℝ} (hq : 1 ≤ q)
    {f : Fin N → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (i : Fin N) :
    let G := fun z => chainValue a t q (fun k => f k z) i
    Continuous G ∧ PeakMeanControl G := by
  intro G
  let g := fun z => ancestorVector a t (fun k => f k z) i
  have hg : Differentiable ℂ g := by
    apply (differentiable_piLp _).mpr
    intro k
    by_cases h : arcAncestor a t i k
    · simpa only [g,ancestorVector,WithLp.ofLp_toLp,if_pos h] using hf k
    · simp only [g,ancestorVector,WithLp.ofLp_toLp,if_neg h]
      exact differentiable_const _
  have ht : 0 ≤ q-1 := by linarith
  constructor
  · exact Complex.continuous_ofReal.comp ((hf i).continuous.norm.mul
      (hg.continuous.norm.rpow_const (fun _ => Or.inr ht)))
  · intro z hz
    have he (w : ℂ) : ‖G w‖ₑ = ‖f i w‖ₑ * ‖g w‖ₑ ^ (q-1) := by
      change ‖((‖f i w‖ * ‖g w‖ ^ (q-1) : ℝ) : ℂ)‖ₑ = _
      rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
        ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht,
        ofReal_norm,ofReal_norm]
    simp_rw [he]
    exact disc_pair_vector (hf i) hg hz ht

theorem chainValue_window {a t : Fin N → ℝ} (ht : ∀ i, t i ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (v : Fin N → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ i, if z ∈ discWindow (a i) (t i) then ‖v i‖ ^ 2 else 0) ^ q ≤
      q * ∑ i, if z ∈ discWindow (a i) (t i) then ‖chainValue a t q v i‖ ^ 2 else 0 := by
  let w := fun i => if z ∈ discWindow (a i) (t i) then ‖v i‖ ^ 2 else (0 : ℝ)
  let B := fun i => ‖ancestorVector a t v i‖ ^ 2
  have hw (i) : 0 ≤ w i := by unfold w; split <;> positivity
  have h (i) (hi : 0 < w i) (S : Finset (Fin N)) (hs : ∀ k ∈ S, t i ≤ t k) :
      ∑ k ∈ S, w k ≤ B i := by
    have hzi : z ∈ discWindow (a i) (t i) := by
      by_contra h
      simp [w,h] at hi
    unfold B
    rw [ancestorVector_sq]
    refine le_trans (b := ∑ k ∈ S, if arcAncestor a t i k then ‖v k‖^2 else 0) ?_ ?_
    · refine Finset.sum_le_sum fun k hk => ?_
      by_cases hzk : z ∈ discWindow (a k) (t k)
      · simp [w,hzk,discWindow_arcAncestor (ht i) (ht k) (hs k hk) hz hzi hzk]
      · simp only [w,if_neg hzk]; split <;> positivity
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by
        split <;> positivity)
  refine (chain_weighted_upper t w B hw (fun i => sq_nonneg _) h hq).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hzi : z ∈ discWindow (a i) (t i) <;> simp [w,B,hzi,chainValue_sq _ _ hq]

theorem chainValue_boundary {a t : Fin N → ℝ} (ht : ∀ i, t i ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (v : Fin N → ℂ) (x : Circle1) :
    (∑ i, if x ∈ circleArc (a i) (t i) then ‖chainValue a t q v i‖ ^ 2 else 0) ≤
      (∑ i, if x ∈ expandedArc (a i) (t i) 3 then ‖v i‖ ^ 2 else 0) ^ q := by
  let U := fun i => if x ∈ expandedArc (a i) (t i) 3 then ‖v i‖ ^ 2 else (0:ℝ)
  let B := ∑ i, U i
  have hu (i) : 0 ≤ U i := by unfold U; split <;> positivity
  have hb : 0 ≤ B := Finset.sum_nonneg fun i _ => hu i
  have he : B ^ q = B * B ^ (q-1) := by
    conv_lhs => rw [show q = 1+(q-1) by ring, Real.rpow_add_of_nonneg hb (by norm_num)
      (by linarith),Real.rpow_one]
  change _ ≤ B ^ q
  rw [he,show B = ∑ i, U i from rfl,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : x ∈ circleArc (a i) (t i)
  · have hii : arcAncestor a t i i := by
      have hx := hi
      rw [circleArc_ball _ (ht i),Metric.mem_ball] at hx
      exact ⟨le_rfl,by rw [dist_self]; linarith [dist_nonneg (x := x) (y := (a i : Circle1))]⟩
    have hB : ‖ancestorVector a t v i‖ ^ 2 ≤ B := by
      rw [ancestorVector_sq]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases h : arcAncestor a t i k
      · simp [h,U,arcAncestor_expand (ht i) h hi]
      · rw [if_neg h]; exact hu k
    rw [if_pos hi,chainValue_sq _ _ hq,show U i = ‖v i‖ ^ 2 from
      if_pos (arcAncestor_expand (ht i) hii hi)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hB (by linarith)) (sq_nonneg _)
  · rw [if_neg hi]
    exact mul_nonneg (hu i) (Real.rpow_nonneg hb _)

theorem masked_sum_convert {X : Type*} (x : X) (S : Fin N → Set X) (v : Fin N → ℂ) :
    ENNReal.ofReal (∑ i, if x ∈ S i then ‖v i‖^2 else 0) =
      ∑ i, (S i).indicator (fun _ => ‖v i‖ₑ^2) x := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split <;> positivity)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : x ∈ S i
  · rw [if_pos hi,indicator_of_mem hi,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  · rw [if_neg hi,indicator_of_notMem hi, ENNReal.ofReal_zero]

theorem chain_output_bound {a t : Fin N → ℝ} (ht : ∀ i, t i ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (v : Fin N → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (∑ i, (discWindow (a i) (t i)).indicator (fun _ => ‖v i‖ₑ ^ 2) z) ^ q ≤
      ENNReal.ofReal q * ∑ i, (discWindow (a i) (t i)).indicator
        (fun _ => ‖chainValue a t q v i‖ₑ ^ 2) z := by
  have h := ENNReal.ofReal_le_ofReal (chainValue_window (a := a) ht hq v hz)
  have hq0 : 0 ≤ q := by linarith
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun i _ => by split <;> positivity)) hq0,
    ENNReal.ofReal_mul hq0] at h
  rw [← masked_sum_convert z (fun i => discWindow (a i) (t i)) v,
      ← masked_sum_convert z (fun i => discWindow (a i) (t i)) (chainValue a t q v)]
  exact h

theorem chain_input_bound {a t : Fin N → ℝ} (ht : ∀ i, t i ≤ 1)
    {q : ℝ} (hq : 1 ≤ q) (v : Fin N → ℂ) (x : Circle1) :
    (∑ i, (circleArc (a i) (t i)).indicator (fun _ => ‖chainValue a t q v i‖ₑ ^ 2) x) ≤
      (∑ i, (expandedArc (a i) (t i) 3).indicator (fun _ => ‖v i‖ₑ ^ 2) x) ^ q := by
  rw [← masked_sum_convert x (fun i => circleArc (a i) (t i)) (chainValue a t q v),
      ← masked_sum_convert x (fun i => expandedArc (a i) (t i) 3) v,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (fun i _ => by split <;> positivity))
        (by linarith)]
  exact ENNReal.ofReal_le_ofReal (chainValue_boundary ht hq v x)

end
end PolydiscLean

