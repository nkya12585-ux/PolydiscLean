import PolydiscLean.CellCoordinates

open Finset
namespace PolydiscLean
noncomputable section

def padCoordinates {k : ℕ} (N : ℕ) {Z : Type*} (a : Fin k → Z → ℂ) (j : Fin N) : Z → ℂ :=
  if h : j.val < k then a ⟨j.val,h⟩ else 0

theorem padCoordinates_energy {k N : ℕ} (h : k ≤ N) {Z : Type*} (a : Fin k → Z → ℂ) (z : Z) :
    ∑ j : Fin N, ‖padCoordinates N a j z‖^2 = ∑ j : Fin k, ‖a j z‖^2 := by
  induction N with
  | zero =>
    have e : k = 0 := Nat.eq_zero_of_le_zero h
    subst k
    rfl
  | succ N ih =>
    by_cases hk : k ≤ N
    · rw [Fin.sum_univ_castSucc]
      simpa [padCoordinates,Nat.not_lt.mpr hk] using ih hk
    · have e : k = N+1 := by omega
      subst k
      exact sum_congr rfl (fun j _ => by simp [padCoordinates,j.isLt])

theorem padCoordinates_diff {k N : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {a : Fin k → Z → ℂ} {S : Set Z} (h : ∀ j, DifferentiableOn ℂ (a j) S) (j : Fin N) :
    DifferentiableOn ℂ (padCoordinates N a j) S := by
  unfold padCoordinates
  split
  · exact h _
  · exact differentiableOn_const (c := (0:ℂ))

theorem uniform_cell_coordinates {ι I Z : Type*} [Fintype ι] [Fintype I]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (center : ι → ℂ) (r : ι → ℝ)
    (d : I → ℕ) (c : ι → I → Z → ℂ) (S : Set Z)
    (hc : ∀ i j, DifferentiableOn ℂ (c i j) S) :
    ∃ N : ℕ, ∃ a : ι → Fin N → Z → ℂ,
      (∀ i j, DifferentiableOn ℂ (a i j) S) ∧
      ∀ i z, ∑ j, ‖a i j z‖^2 =
        ∫ w in Metric.ball (center i) (r i), ‖∑ j, c i j z * (w-center i)^d j‖^2 ∂areaMeasure := by
  classical
  have h (i : ι) := finite_cell_polynomial_coordinates (center i) (r i) d (c i) S (hc i)
  choose n a hd he using h
  let N := (univ : Finset ι).sup n
  refine ⟨N,fun i => padCoordinates N (a i),fun i j => padCoordinates_diff (hd i) j,?_⟩
  intro i z
  exact (padCoordinates_energy (le_sup (f := n) (mem_univ i)) (a i) z).trans (he i z)

end
end PolydiscLean
