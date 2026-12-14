import PolydiscLean.GlueStrip
open MeasureTheory Set Metric Filter
open scoped Topology
namespace PolydiscLean
noncomputable section

def glueSeed (z : DiscPoint) : DiscPoint := fun j => (1/16:ℂ) * (1-z 0) * z j

theorem glueSeed_poly : PairPoly glueSeed := by
  intro j
  exact ⟨MvPolynomial.C (1/16:ℂ) * (1-MvPolynomial.X 0) * MvPolynomial.X j,
    fun z => by simp [glueSeed]⟩

theorem glueSeed_bound (x : Torus2) : ‖glueSeed (pairPoint x)‖ < 1 := by
  have h (j) : ‖pairPoint x j‖ = 1 := by
    fin_cases j <;> exact norm_boundaryPoint _
  refine (pi_norm_lt_iff zero_lt_one).mpr fun j => ?_
  unfold glueSeed
  rw [norm_mul,norm_mul,h,mul_one,norm_div,norm_one]
  have hh := norm_sub_le (1:ℂ) (pairPoint x 0)
  rw [norm_one,h] at hh
  norm_num
  linarith

structure GlueState where
  p : DiscPoint → DiscPoint
  poly : PairPoly p
  range : ∀ x, ‖p (pairPoint x)‖ < 1
  fixed : ∀ w, pairFixed w → p w = glueSeed w
  t : ℝ
  pos : 0 < t
  small : t ≤ 1/2
  K : ℕ
  D : DiscProcess K
  δ : ℝ
  R : ℝ
  tol : 0 < δ
  rad : R < 1
  safe : GlueSafe (p ∘ pairPoint) D.χ δ R

namespace GlueState

def u (s : GlueState) := s.p ∘ pairPoint
def J (s : GlueState) := glueStrip s.t

theorem cont (s : GlueState) : Continuous s.u := s.poly.diff.continuous.comp pairPoint_cont

theorem vanish (s : GlueState) (y : Circle1) : s.u (0,y) = 0 := by
  have he : pairPoint (0,y) 0 = 1 := by simp [pairPoint,boundaryPoint]
  rw [u,Function.comp_apply,s.fixed _ (Or.inr (Or.inr he))]
  funext j
  simp [glueSeed,he]

theorem strip (s : GlueState) : PairStrip s.J := glueStrip_valid s.pos s.small

theorem mass (s : GlueState) : haar2.real s.J = s.t :=
  glueStrip_mass s.pos (by linarith [s.small])

theorem initial : Nonempty GlueState := by
  obtain ⟨D⟩ := discProcess_exists 0
  obtain ⟨δ,R,hd,hr,hs⟩ := glueSafe_exists (glueSeed_poly.diff.continuous.comp pairPoint_cont)
    glueSeed_bound D.χ.continuous
  exact ⟨⟨glueSeed,glueSeed_poly,glueSeed_bound,fun _ _ => rfl,
    1/2,by norm_num,le_rfl,0,D,δ,R,hd,hr,hs⟩⟩

structure Move (s v : GlueState) (n : ℕ) : Prop where
  shrink : v.t ≤ s.t/4
  depth : (n:ℝ) + 1 ≤ v.t * v.K
  budget : v.δ ≤ s.δ/2
  off : ∀ x ∉ v.J, dist (v.u x) (s.u x) < s.δ/2
  mass : v.t/10 ≤ stripMean v.J v.D.χ v.u
  test : ∀ P, DiscUnit P → stripMean v.J (discSq P) v.u ≤ v.t * insertBound

end GlueState
end
end PolydiscLean

