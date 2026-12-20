module

public import Novikov.PathAffineDerivatives
public import Novikov.PathFullMotionDerivativeBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

def prefixTimeDelta (i k : ℤ) : ℝ := if i=k then 1 else 0

def prefixTimeMatrix (n r : ℕ) (i k : ℤ) : ℝ :=
  if r=0 then prefixTimeDelta i k else if i=((n+r:ℕ):ℤ) then prefixTimeDelta i k-prefixTimeDelta (i-1) k else
    (if i<(n:ℤ) then prefixTimeDelta i k else if i=(n:ℤ) then 0 else prefixTimeDelta (i-1) k)-prefixTimeDelta (((n+r:ℕ):ℤ)-1) k

theorem prefixTimeMatrix_bound (n r : ℕ) (i k : ℤ) : |prefixTimeMatrix n r i k| ≤ 1 := by
  unfold prefixTimeMatrix prefixTimeDelta
  split_ifs <;> norm_num

private theorem prefixTimeDelta_sum (T : Finset ℤ) (v : ℤ→ℝ) (i : ℤ) :
    (∑ k∈T,prefixTimeDelta i k*v k) = if i∈T then v i else 0 := by
  classical
  simp [prefixTimeDelta,ite_mul,Finset.sum_ite_eq]

theorem prefixTimeMatrix_coordinates (n r m : ℕ) (hr : r ≤ m) (v : ℤ→ℝ) (i : ℤ)
    (hi : i∈chartAxes (n+r)) :
    linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v i =
      concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) i := by
  have hi' := Finset.mem_Ico.mp hi
  rw [prefixAbsoluteCuts_agree n r m hr v i hi]
  by_cases h : r=0
  · subst r
    unfold linearCoordinates prefixTimeMatrix
    simp only [ite_true]
    rw [prefixTimeDelta_sum,ite_eq_left (show i∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨hi'.1,by omega⟩)]
    rfl
  · rw [absoluteMotionCuts_formula n r v i (by omega) hi]
    unfold linearCoordinates prefixTimeMatrix
    simp only [ite_eq_right h,ite_eq_right (show i ≠ ((n+r:ℕ):ℤ) by omega),sub_mul,Finset.sum_sub_distrib]
    rw [prefixTimeDelta_sum,ite_eq_left (show (((n+r:ℕ):ℤ)-1)∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
    by_cases hn : i<(n:ℤ)
    · simp only [hn,ite_true]
      rw [prefixTimeDelta_sum,ite_eq_left (show i∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨hi'.1,by omega⟩)]
    · simp only [hn,ite_false]
      by_cases hn' : i=(n:ℤ)
      · simp [hn']
      · simp only [hn',ite_false]
        rw [prefixTimeDelta_sum,ite_eq_left (show i-1∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]

theorem prefixTimeMatrix_next (n r m : ℕ) (hr : r < m) (v : ℤ→ℝ) :
    linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v ((n+r:ℕ):ℤ) =
      concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) ((n+r:ℕ):ℤ) := by
  rw [prefixAbsoluteCuts_next n r m hr]
  unfold linearCoordinates prefixTimeMatrix
  by_cases h : r=0
  · simp only [ite_eq_left h,sub_zero]
    rw [prefixTimeDelta_sum,ite_eq_left (show ((n+r:ℕ):ℤ)∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]
  · simp only [ite_eq_right h,ite_true,sub_mul,Finset.sum_sub_distrib]
    rw [prefixTimeDelta_sum,prefixTimeDelta_sum,ite_eq_left (show ((n+r:ℕ):ℤ)∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨by omega,by omega⟩),ite_eq_left (show (((n+r:ℕ):ℤ)-1)∈chartAxes (n+m) from Finset.mem_Ico.mpr ⟨by omega,by omega⟩)]

theorem prefixTimeMatrix_depends (n r m : ℕ) (hr : r ≤ m) (v : ℤ→ℝ) (f : LocalForm)
    (hf : DependsOnAxes (chartAxes (n+r)) f) :
    f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) =
      f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)) := by
  apply hf
  intro i hi
  exact prefixTimeMatrix_coordinates n r m hr v i hi

theorem prefixTimeMatrix_depends_next (n r m : ℕ) (hr : r < m) (v : ℤ→ℝ) (f : LocalForm)
    (hf : DependsOnAxes (chartAxes (n+r+1)) f) :
    f (linearCoordinates (chartAxes (n+m)) (prefixTimeMatrix n r) v) =
      f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)) := by
  apply hf
  intro i hi
  rw [chartAxes_succ] at hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact prefixTimeMatrix_next n r m hr v
  · exact prefixTimeMatrix_coordinates n r m hr.le v i hi

theorem absoluteMotionHom_coefficient_sum (n r : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+r)) f)
    (I : Finset ℤ) :
    absoluteMotionHom n r f I = ∑ J∈(chartAxes (n+r)).powerset, f J * absoluteMotionHom n r (monomialForm J) I := by
  conv_lhs => rw [supportedOn_expansion _ f hf,map_sum]
  rw [Gr.sum_apply]
  simp only [map_mul,absoluteMotionHom_scalar,Gr.scalar_mul_apply]

theorem absoluteMotionHom_derivs (n r : ℕ) (f : LocalForm) (hf : Gr.GCD ∞ f)
    (haxes : ∀ v, supportedOn (chartAxes (n+r)) (f v)) (l : List ℤ) :
    localDerivs l (fun v=>absoluteMotionHom n r (f v)) = fun v=>absoluteMotionHom n r (localDerivs l f v) := by
  funext v; ext I
  rw [localDerivs_coeff]
  have he : (fun v=>absoluteMotionHom n r (f v) I) = fun v=>∑ J∈(chartAxes (n+r)).powerset,
      absoluteMotionHom n r (monomialForm J) I * f v J := by
    funext w
    rw [absoluteMotionHom_coefficient_sum _ _ _ (haxes w)]
    apply Finset.sum_congr rfl; intro J _; ring
  rw [he,coordinateDerivatives_sum]
  · simp_rw [coordinateDerivatives_const_mul,← localDerivs_coeff]
    rw [absoluteMotionHom_coefficient_sum]
    · apply Finset.sum_congr rfl; intro J _; ring
    · intro J hJ
      rw [localDerivs_coeff,show (fun w=>f w J)=fun _=>0 from funext fun w=>haxes w J hJ,formCoordinateDerivs_zero]
  · intro J _
    exact (Gr.CD.const _).mul (hf J)

end Novikov.PathCalculus
