import PolydiscLean.SchDecay
open Finset
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace PolydiscLean
noncomputable section
variable {d : ℕ}

def schChunk (k : Fin d → ℕ) (x : schHardy d) (z : Fin d → ℂ) :=
  ∑ a ∈ schOffsetFinset k, x (schBin k + a) * schMonomial (schBin k + a) z

def schChunkMass (k : Fin d → ℕ) (x : schHardy d) :=
  ∑ a ∈ schOffsetFinset k, ‖x (schBin k + a)‖ₑ ^ 2

theorem schChunk_continuous (k : Fin d → ℕ) (x : schHardy d) : Continuous (schChunk k x) :=
  continuous_finsetSum _ fun a _ => continuous_const.mul (schMonomial_diff _).continuous

theorem schChunk_factor (k : Fin d → ℕ) (x : schHardy d) (z : Fin d → ℂ) :
    schChunk k x z = schMonomial (schBin k) z *
      schPolynomial (schOffsetFinset k) (fun a => x (schBin k + a)) z := by
  rw [schChunk,schPolynomial,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [schMonomial,Pi.add_apply,pow_add,prod_mul_distrib]
  ring

theorem schChunk_sum (x : schHardy d) {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    HasSum (fun k => schChunk k x z) ⟪schKernel z,x⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (schKernel z) x
  have he := (schFrequencyEquiv d).hasSum_iff.mpr h
  apply he.sigma
  intro k
  let g := fun u : SchOffset k => ⟪schKernel z (schFrequencyEquiv d ⟨k,u⟩), x (schFrequencyEquiv d ⟨k,u⟩)⟫_ℂ
  change HasSum g (schChunk k x z)
  suffices hh : schChunk k x z = ∑ u, g u by rw [hh]; exact hasSum_fintype _
  rw [schChunk,schOffsetFinset,sum_map]
  refine sum_congr rfl fun u _ => ?_
  unfold g
  rw [schKernel_apply hz,RCLike.inner_apply,Complex.conj_conj]
  rfl

theorem schChunkMass_sum (x : schHardy d) : ∑' k, schChunkMass k x = ‖x‖ₑ ^ 2 := by
  rw [← schParseval (schHardyBasis d) x]
  simp_rw [schHardyBasis_eq,schBasis,lp.inner_single_left]
  simpa only [schChunkMass,RCLike.inner_apply,map_one,mul_one] using
    (schFrequency_sum (fun a => ‖x a‖ₑ ^ 2)).symm

def schChunkKernel (k : Fin d → ℕ) (z : Fin d → ℂ) :=
  ∑ a ∈ schOffsetFinset k, conj (schMonomial (schBin k + a) z) • schBasis (schBin k + a)

theorem schChunk_inner (k : Fin d → ℕ) (z : Fin d → ℂ) (x : schHardy d) :
    ⟪schChunkKernel k z,x⟫_ℂ = schChunk k x z := by
  rw [schChunkKernel,sum_inner,schChunk]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_smul_left,Complex.conj_conj,schBasis,lp.inner_single_left,mul_comm]
  simp

theorem schChunkKernel_norm (k : Fin d → ℕ) (z : Fin d → ℂ) :
    ‖schChunkKernel k z‖ₑ ^ 2 =
      ∑ a ∈ schOffsetFinset k, ‖schMonomial (schBin k + a) z‖ₑ ^ 2 := by
  have ho : Orthonormal ℂ (fun a => schBasis (schBin k + a)) := by
    simp_rw [← schHardyBasis_eq]
    exact (schHardyBasis d).orthonormal.comp _ (fun _ _ h => add_left_cancel h)
  have he := ho.inner_sum (fun a => conj (schMonomial (schBin k + a) z))
    (fun a => conj (schMonomial (schBin k + a) z)) (schOffsetFinset k)
  have hh : ‖schChunkKernel k z‖ ^ 2 =
      ∑ a ∈ schOffsetFinset k, ‖schMonomial (schBin k + a) z‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [inner_self_eq_norm_sq_to_K,Complex.conj_conj,Complex.mul_conj'] at he
    simp only [Complex.ofReal_pow]
    exact he
  rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),hh,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

end
end PolydiscLean
