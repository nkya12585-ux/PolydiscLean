import PolydiscLean.PhaseWave
open MeasureTheory Finset AddCircle
open scoped ComplexConjugate
namespace PolydiscLean
noncomputable section

def waveMap (n : ℕ) : C(Circle1,ℂ) :=
  ⟨fun x => phaseWave n x, Complex.continuous_ofReal.comp (phaseWave_cont n)⟩

theorem waveMap_mem (n : ℕ) : waveMap n ∈ (@fourierSubalgebra (1:ℝ)) := by
  let A := @fourierSubalgebra (1:ℝ)
  have hf (m : ℤ) : fourier m ∈ A := Algebra.subset_adjoin ⟨m,rfl⟩
  induction n with
  | zero =>
    have he : waveMap 0 = (2:ℂ)⁻¹ • ((fourier 1 : C(Circle1,ℂ)) + fourier (-1)) := by
      apply ContinuousMap.ext
      intro x
      simp only [waveMap,ContinuousMap.coe_mk,phaseWave,ContinuousMap.smul_apply,
        ContinuousMap.add_apply,smul_eq_mul,fourier_neg,Complex.add_conj]
      push_cast
      ring
    rw [he]
    exact A.smul_mem (A.add_mem (hf _) (hf _)) _
  | succ n ih =>
    have he : waveMap (n+1) = (2:ℂ)⁻¹ •
        (waveMap n * ((3 : ℂ) • (1 : C(Circle1,ℂ)) - waveMap n ^ 2)) := by
      apply ContinuousMap.ext
      intro x
      simp only [waveMap,ContinuousMap.coe_mk,phaseWave,ContinuousMap.smul_apply,smul_eq_mul,
        ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.pow_apply]
      push_cast
      ring
    rw [he]
    exact A.smul_mem (A.mul_mem ih (A.sub_mem (A.smul_mem A.one_mem _) (A.pow_mem ih _))) _

theorem phaseWave_digits (n : ℕ) :
    ∃ (D : ℕ) (c : Digit D → ℂ), ∀ x : Circle1,
      ((1 + phaseWave n x : ℝ) : ℂ) = ∑ m : Digit D, c m * fourier m.val x := by
  have hm : (1 : C(Circle1,ℂ)) + waveMap n ∈
      Submodule.span ℂ (Set.range (@fourier (1:ℝ))) := by
    rw [← fourierSubalgebra_coe]
    exact (@fourierSubalgebra (1:ℝ)).add_mem (one_mem _) (waveMap_mem n)
  obtain ⟨f,hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let D := f.support.sup Int.natAbs
  have hs : f.support ⊆ Icc (-(D:ℤ)) (D:ℤ) := by
    intro m h
    have hle : m.natAbs ≤ D := le_sup (f := Int.natAbs) h
    exact mem_Icc.mpr (by omega)
  refine ⟨D,fun m => f m.val,fun x => ?_⟩
  have he := congrArg (fun g : C(Circle1,ℂ) => g x) hf
  simp only [Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    ContinuousMap.add_apply,ContinuousMap.one_apply,waveMap,ContinuousMap.coe_mk] at he
  rw [Complex.ofReal_add,Complex.ofReal_one,← he]
  refine (sum_subset hs (f := fun m => f m * fourier m x) ?_).trans ?_
  · intro m _ hn
    rw [Finsupp.notMem_support_iff.mp hn,zero_mul]
  · exact (sum_attach _ _).symm

end
end PolydiscLean

