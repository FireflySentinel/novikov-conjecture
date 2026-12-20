module

public import Novikov.PathAbsoluteBound
public import Novikov.PathTerminalBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr
open scoped BigOperators



theorem concatMotionForms_dv_supported (n m : ℕ) (i : ℤ) (hi : i∈chartAxes (n+m)) :
    supportedOn (chartAxes (n+m)) (concatMotionForms n m (Gr.dv i)) := by
  have hi' := Finset.mem_Ico.mp hi
  rw [concatMotionForms_dv n m i hi'.1,sub_eq_add_neg]
  refine supportedOn.add ?_ ?_
  · split_ifs
    · exact supportedOn.zero _
    · exact supportedOn.dv hi
  · apply supportedOn.neg
    unfold timeAxisSum
    apply supportedOn.sum
    intro r hr
    split_ifs
    · apply supportedOn.dv
      have := Finset.mem_range.mp hr
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · exact supportedOn.zero _

theorem concatMotionForms_supported (n m : ℕ) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+m)) f) :
    supportedOn (chartAxes (n+m)) (concatMotionForms n m f) := by
  have hmono (I : Finset ℤ) (hI : I⊆chartAxes (n+m)) :
      supportedOn (chartAxes (n+m)) (concatMotionForms n m (monomialForm I)) := by
    induction I using Finset.induction_on_min with
    | empty =>
      rw [monomialForm_empty,map_one,Gr.one_eq_scalar]
      exact supportedOn.scalar _ _
    | insert i I hlt ih =>
      rw [monomialForm_insert_min _ _ hlt,map_mul]
      exact supportedOn.mul (concatMotionForms_dv_supported n m i (hI (Finset.mem_insert_self _ _)))
        (ih (fun j hj => hI (Finset.mem_insert_of_mem hj)))
  rw [supportedOn_expansion _ f hf,map_sum]
  apply supportedOn.sum
  intro I hI
  rw [map_mul,concatMotionForms_scalar]
  exact supportedOn.mul (supportedOn.scalar _ _) (hmono I (Finset.mem_powerset.mp hI))

theorem inverseCumulativeHom_prefix (n r m : ℕ) (hr : r ≤ m) (f : Gr ℝ) (hf : supportedOn (chartAxes (n+r)) f) :
    inverseCumulativeHom n m f = inverseCumulativeHom n r f := by
  apply ringHom_ext_supported _ _ _ _ _ f hf
  · intro a; rw [inverseCumulativeHom_scalar,inverseCumulativeHom_scalar]
  · intro i hi
    have hi' := Finset.mem_Ico.mp hi
    rw [inverseCumulativeHom_dv,inverseCumulativeHom_dv]
    by_cases h : (n:ℤ) < i
    · rw [ite_eq_left ⟨h,by omega⟩,ite_eq_left ⟨h,by omega⟩]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem absoluteTimeForm_prefix (n r m : ℕ) (hr : r ≤ m) (f : LocalForm) (hf : ∀ v, supportedOn (chartAxes (n+r)) (f v)) (v : ℤ→ℝ) :
    absoluteTimeForm n m (concatMotionPullback n r f) v =
      absoluteMotionHom n r (f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v))) := by
  rw [absoluteTimeForm,shearSequence_eval]
  change inverseCumulativeHom n m (concatMotionForms n r (f (concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v)))) = _
  rw [inverseCumulativeHom_prefix n r m hr _ (concatMotionForms_supported n r _ (hf _))]
  rfl

theorem prefixAbsoluteCuts_agree (n r m : ℕ) (hr : r ≤ m) (v : ℤ→ℝ) (i : ℤ)
    (hi : i∈chartAxes (n+r)) :
    concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) i =
      concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n r)) v) i := by
  have hi' := Finset.mem_Ico.mp hi
  rw [concatMotionCuts_formula n r _ i hi'.1,concatMotionCuts_formula n r _ i hi'.1]
  have he (j : ℤ) (hj : j < ((n+r:ℕ):ℤ)) :
      shearCoordinates (inverseShears (cumulativeShears n m)) v j =
        shearCoordinates (inverseShears (cumulativeShears n r)) v j := by
    rw [inverseCumulativeCoordinates,inverseCumulativeCoordinates]
    by_cases h : (n:ℤ) < j
    · rw [ite_eq_left ⟨h,by omega⟩,ite_eq_left ⟨h,by omega⟩]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [he i hi'.2]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [he _ (by omega)]

theorem prefixAbsoluteCuts_next (n r m : ℕ) (hr : r < m) (v : ℤ→ℝ) :
    concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) (n+r:ℕ) =
      v (n+r:ℕ) - (if r=0 then 0 else v (((n+r:ℕ):ℤ)-1)) := by
  rw [concatMotionCuts_formula n r _ _ (by omega),ite_eq_right (by simp)]
  have hz : (∑ k ∈ Finset.range r, if ((n+r:ℕ):ℤ) ≤ ((n+k:ℕ):ℤ) then
      shearCoordinates (inverseShears (cumulativeShears n m)) v (n+k:ℕ) else 0)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [ite_eq_right (by have := Finset.mem_range.mp hk; omega)]
  rw [hz,sub_zero,inverseCumulativeCoordinates]
  by_cases h : r=0
  · subst r; simp
  · rw [ite_eq_right h,ite_eq_left (by omega)]

theorem absoluteChronological_prefix (n r m : ℕ) (hr : r ≤ m) (v : ℤ→ℝ) (hv : absoluteChronological n m v) :
    absoluteChronological n r v := by
  refine ⟨hv.1,hv.2.1,?_,?_⟩
  · intro i hi hj; exact hv.2.2.1 _ hi (by omega)
  · intro i j hi hij hj; exact hv.2.2.2 _ _ hi hij (by omega)

theorem prefixAbsoluteCuts_valid (n r m : ℕ) (hr : r ≤ m) (v : ℤ→ℝ) (hv : absoluteChronological n m v) :
    validCutCoordinates (fun i : Fin (n+r) => concatMotionCuts n r
      (shearCoordinates (inverseShears (cumulativeShears n m)) v) i.val) := by
  have he : (fun i : Fin (n+r) => concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n m)) v) i.val) =
    fun i : Fin (n+r) => concatMotionCuts n r (shearCoordinates (inverseShears (cumulativeShears n r)) v) i.val := by
    funext i
    exact prefixAbsoluteCuts_agree n r m hr v _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [he]
  by_cases h : r=0
  · subst r
    simpa [concatMotionCuts,inverseShears,cumulativeShears,shearCoordinates] using
      (show validCutCoordinates (fun i : Fin (n+0) => v i.val) from ⟨fun i j hij => hv.1 _ _ (by omega) (by omega) (by omega),fun i => hv.2.1 _ (by omega) (by omega)⟩)
  · exact absoluteMotionCuts_valid n r (by omega) v (absoluteChronological_prefix n r m hr v hv)

end Novikov.PathCalculus
