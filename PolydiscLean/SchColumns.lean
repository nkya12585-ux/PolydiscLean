import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
open Filter
open scoped ENNReal Topology
namespace PolydiscLean
noncomputable section
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

abbrev schSeq (ι E : Type) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

theorem schColumns_bound (v : schSeq ι E) (x : schSeq ι ℂ) :
    Summable (fun i => x i • v i) ∧ ‖∑' i, x i • v i‖ ≤ ‖v‖ * ‖x‖ := by
  have hp : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    simpa using Real.HolderConjugate.two_two
  obtain ⟨C,_,hc,hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg hp (norm_nonneg x)
    (norm_nonneg v) (fun i => norm_nonneg (x i)) (fun i => norm_nonneg (v i))
    (lp.hasSum_norm hp.pos x) (lp.hasSum_norm hp.pos v)
  have he : HasSum (fun i => ‖x i • v i‖) C := by simpa only [norm_smul] using hs
  rw [mul_comm] at hc
  exact ⟨he.summable.of_norm,(norm_tsum_le_tsum_norm he.summable).trans
    (he.tsum_eq.trans_le hc)⟩

def schSynthesis (v : schSeq ι E) : schSeq ι ℂ →L[ℂ] E :=
  LinearMap.mkContinuous
    ({ toFun := fun x => ∑' i, x i • v i
       map_add' := by
         intro x y
         simp only [lp.coeFn_add, Pi.add_apply,add_smul]
         exact (schColumns_bound v x).1.tsum_add (schColumns_bound v y).1
       map_smul' := by
         intro c x
         simp only [RingHom.id_apply,lp.coeFn_smul,Pi.smul_apply,smul_assoc]
         exact ((schColumns_bound v x).1.tsum_const_smul c) } :
         schSeq ι ℂ →ₗ[ℂ] E)
    ‖v‖ (fun x => (schColumns_bound v x).2)

theorem schSynthesis_apply (v : schSeq ι E) (x : schSeq ι ℂ) :
    schSynthesis v x = ∑' i, x i • v i := rfl

theorem schSynthesis_single [DecidableEq ι] (v : schSeq ι E) (i : ι) (c : ℂ) :
    schSynthesis v (lp.single 2 i c) = c • v i := by
  rw [schSynthesis_apply,tsum_eq_single i,lp.single_apply_self]
  intro j hj
  rw [lp.single_apply_ne _ _ _ hj,zero_smul]

def schColumnMap : schSeq ι E →L[ℂ] (schSeq ι ℂ →L[ℂ] E) :=
  LinearMap.mkContinuous
    ({ toFun := schSynthesis
       map_add' := by
         intro v w
         ext x
         simp only [ContinuousLinearMap.add_apply,schSynthesis_apply,lp.coeFn_add,
           Pi.add_apply,smul_add]
         exact (schColumns_bound v x).1.tsum_add (schColumns_bound w x).1
       map_smul' := by
         intro c v
         ext x
         simp only [RingHom.id_apply,ContinuousLinearMap.smul_apply,schSynthesis_apply,
           lp.coeFn_smul,Pi.smul_apply]
         simp_rw [smul_comm (x _) c]
         exact ((schColumns_bound v x).1.tsum_const_smul c) } :
         schSeq ι E →ₗ[ℂ] (schSeq ι ℂ →L[ℂ] E))
    1 (by
      intro v
      rw [one_mul]
      exact (schSynthesis v).opNorm_le_bound (norm_nonneg _) fun x => (schColumns_bound v x).2)

theorem schSynthesis_compact (v : schSeq ι E) : IsCompactOperator (schSynthesis v) := by
  classical
  let T : schSeq ι E →L[ℂ] (schSeq ι ℂ →L[ℂ] E) := schColumnMap
  have hs := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v).map T T.continuous
  have h (i : ι) : IsCompactOperator (T (lp.single 2 i (v i))) := by
    let A : schSeq ι ℂ →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i
    let B : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight (v i)
    have he : ⇑(T (lp.single 2 i (v i))) = B ∘ A := by
      funext x
      change schSynthesis (lp.single 2 i (v i) : schSeq ι E) x = x i • v i
      rw [schSynthesis_apply,tsum_eq_single i,lp.single_apply_self]
      intro j hj
      rw [lp.single_apply_ne _ _ _ hj,smul_zero]
    rw [he]
    exact (isCompactOperator_of_locallyCompactSpace_dom A).clm_comp B
  refine isCompactOperator_of_tendsto hs (Eventually.of_forall fun s => ?_)
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

end
end PolydiscLean

