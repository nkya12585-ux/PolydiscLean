import PolydiscLean.PhaseProfile
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section
namespace PhaseProfile
variable (P : PhaseProfile)

theorem half_band {B : ℕ} (hb : 2*P.D+2 ≤ B) (a : ℕ) (y : ℤ) :
    LevelBand B a (a+1) (fun z => P.F (treePhase ((B:ℤ)^a) y z) / 2) (1/2) := by
  have h := treePhase_band (B := B) (by omega) a y univ P.c (fun i => i.val)
    (fun i _ => by have := mem_Icc.mp i.property; apply abs_le.mpr; constructor <;> omega) P.F P.expansion
  rw [P.mean] at h
  unfold LevelBand at *
  simpa only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_ofNat,
    mul_comm] using TreeBand.scale h (2:ℂ)⁻¹

theorem square_band {B : ℕ} (hb : 2*P.D+2 ≤ B) (a : ℕ) (y : ℤ) :
    LevelBand B a (a+1) (fun z => P.F (treePhase ((B:ℤ)^a) y z)^2 / 2) P.moment := by
  refine treePhase_band (by omega) a y (univ : Finset (Digit P.D × Digit P.D))
    (fun ij => P.c ij.1 * P.c ij.2 / 2) (fun ij => ij.1.val + ij.2.val)
    ?_ (fun x => P.F x ^ 2 / 2) ?_
  · intro ij _
    have h := mem_Icc.mp ij.1.property
    have k := mem_Icc.mp ij.2.property
    apply abs_le.mpr
    constructor <;> omega
  · intro u
    push_cast
    rw [P.expansion,sq,Finset.sum_mul_sum,Fintype.sum_prod_type,Finset.sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [fourier_add]
    ring

def node (B K d i : ℕ) (z : Torus2) :=
  P.F (treePhase ((B:ℤ)^preorder d (K-d) i) ((B:ℤ)^preorder d (K-d) (2^d-1-i)) z) / 2

theorem node_range (B K d i : ℕ) (z : Torus2) : P.node B K d i z ∈ Set.Icc (0:ℝ) 1 := by
  unfold node
  generalize treePhase _ _ _ = u
  have := P.bounds u
  constructor <;> linarith [this.1,this.2]

def event (B K : ℕ) := treeEvent (P.node B K) K 0 0

theorem event_bound {B : ℕ} (hb : 2*P.D+2 ≤ B) (K : ℕ) :
    (∫ z, P.event B K z ∂haar2) ≤ 4 / (K+4 : ℝ) := by
  refine treeEvent_mean (by omega : 1 ≤ B) _ ?_
  intro d r i hr
  unfold node
  rw [show K-d=r by omega]
  exact P.half_band hb _ _

end PhaseProfile
end
end PolydiscLean

