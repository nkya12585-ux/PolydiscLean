import PolydiscLean.SliceMean
import PolydiscLean.PeriodicArc
open MeasureTheory Finset
namespace PolydiscLean
noncomputable section

theorem path_shift {B : ℕ} (hb : 0 < B) (K i : ℕ) {h j : ℕ} (hj : h ≤ j) (u : ℝ) :
    pathFreq B K i j • ((u+1/((B^pathRank K i h : ℕ):ℝ) : ℝ) : Circle1) =
      pathFreq B K i j • (u : Circle1) := by
  have hd : B^pathRank K i h ∣ B^pathRank K i j :=
    pow_dvd_pow B ((strictMono_nat_of_lt_succ (path_strict K i)).monotone hj)
  obtain ⟨n,hn⟩ := hd
  let q : ℝ →+ Circle1 := QuotientAddGroup.mk' _
  have he (x : ℝ) : (x : Circle1) = q x := rfl
  rw [he,he u,← map_zsmul,← map_zsmul,zsmul_eq_mul,zsmul_eq_mul,mul_add]
  have ht : (pathFreq B K i j : ℝ) * (1/((B^pathRank K i h : ℕ):ℝ)) = ((n:ℤ):ℝ) := by
    unfold pathFreq
    rw [hn]
    push_cast
    field_simp
  rw [ht]
  exact circle_shift _ _

namespace PhaseProfile
variable (P : PhaseProfile)

theorem rest_cont (B K i h : ℕ) : Continuous (P.rest B K i h) := by
  unfold rest pathValue treePhase
  exact continuous_finsetProd _ fun _ _ => P.cont.comp (by fun_prop)

theorem rest_nn (B K i h : ℕ) (z : Torus2) : 0 ≤ P.rest B K i h z :=
  prod_nonneg (fun _ _ => (P.bounds _).1)

theorem rest_arc0 {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i h : ℕ)
    (a x : ℝ) (hx : x ≤ 1) (hw : 1 ≤ x * (pathFreq B K i h : ℝ)) (v : Circle1) :
    ∫ u in expandedArc a x 1, P.rest B K i h (u,v) ∂haar1 ≤ 2*x := by
  have hb' : 0 < B := by omega
  let s : Circle1 → Torus2 := fun u => (u,v)
  have hs : Continuous s := by unfold s; fun_prop
  refine periodic_arc (fun u => P.rest B K i h (s u)) ((P.rest_cont _ _ _ _).comp hs)
    (fun u => P.rest_nn _ _ _ _ _) (P.rest_mean hb K i h s hs ?_)
    (pow_pos hb' (pathRank K i h)) ?_ a x hx (by simpa only [pathFreq,Int.cast_natCast] using hw)
  · intro m n hm hn
    simp only [s,char2]
    rw [integral_mul_const,haar_zero hm,zero_mul]
  · intro u
    refine prod_congr rfl fun j hj => ?_
    simp only [s,pathValue,treePhase,path_shift hb' K i (mem_Ico.mp hj).1]

theorem rest_arc1 {B : ℕ} (hb : 2*P.D+2 ≤ B) (K i h : ℕ)
    (a x : ℝ) (hx : x ≤ 1) (hw : 1 ≤ x * (pathFreq B K (2^K-1-i) h : ℝ)) (v : Circle1) :
    ∫ u in expandedArc a x 1, P.rest B K i h (v,u) ∂haar1 ≤ 2*x := by
  have hb' : 0 < B := by omega
  let s : Circle1 → Torus2 := fun u => (v,u)
  have hs : Continuous s := by unfold s; fun_prop
  refine periodic_arc (fun u => P.rest B K i h (s u)) ((P.rest_cont _ _ _ _).comp hs)
    (fun u => P.rest_nn _ _ _ _ _) (P.rest_mean hb K i h s hs ?_)
    (pow_pos hb' (pathRank K (2^K-1-i) h)) ?_ a x hx (by simpa only [pathFreq,Int.cast_natCast] using hw)
  · intro m n hm hn
    simp only [s,char2]
    rw [integral_const_mul,haar_zero hn,mul_zero]
  · intro u
    refine prod_congr rfl fun j hj => ?_
    simp only [s,pathValue,treePhase,path_shift hb' K (2^K-1-i) (mem_Ico.mp hj).1]

end PhaseProfile
end
end PolydiscLean
