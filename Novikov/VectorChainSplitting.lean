module

public import Novikov.ChainClassNaturality
public import Mathlib.LinearAlgebra.Basis.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ShortComplex LinearMap
open scoped Classical

namespace Novikov

universe u

variable (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)

abbrev chainCycleSubmodule (n : ℕ) := LinearMap.ker (C.d n (n-1)).hom

abbrev chainCycleIncl (n : ℕ) := (chainCycleSubmodule C n).subtype

def chainCycleRetract (n : ℕ) : C.X n →ₗ[ℚ] chainCycleSubmodule C n :=
  ((chainCycleIncl C n).exists_leftInverse_of_injective (ker_eq_bot.mpr Subtype.val_injective)).choose

lemma chainCycleRetract_apply (n : ℕ) (z : chainCycleSubmodule C n) : chainCycleRetract C n z.1 = z :=
  LinearMap.congr_fun ((chainCycleIncl C n).exists_leftInverse_of_injective (ker_eq_bot.mpr Subtype.val_injective)).choose_spec z

lemma chainCycleRetract_id_of_cycle (n : ℕ) (x : C.X n) (hx : x ∈ chainCycleSubmodule C n) : (chainCycleRetract C n x).1 = x :=
  congrArg Subtype.val (chainCycleRetract_apply C n ⟨x,hx⟩)

set_option backward.isDefEq.respectTransparency false in
lemma chainBoundary_isCycle (n : ℕ) (x : C.X (n+1)) : C.d (n+1) n x ∈ chainCycleSubmodule C n := by
  apply LinearMap.mem_ker.mpr
  change C.d n (n-1) (C.d (n+1) n x) = 0
  rw [←CategoryTheory.comp_apply,HomologicalComplex.d_comp_d]
  rfl

def chainHomologySection (n : ℕ) : C.homology n →ₗ[ℚ] chainCycleSubmodule C n :=
  ((chainClass C n).exists_rightInverse_of_surjective (range_eq_top.mpr (chainClass_surjective C n))).choose

lemma chainHomologySection_apply (n : ℕ) (x : C.homology n) : chainClass C n (chainHomologySection C n x) = x :=
  LinearMap.congr_fun ((chainClass C n).exists_rightInverse_of_surjective (range_eq_top.mpr (chainClass_surjective C n))).choose_spec x

def chainSplitProjection (n : ℕ) : C.X n →ₗ[ℚ] C.homology n := (chainClass C n).comp (chainCycleRetract C n)

def chainSplitInclusion (n : ℕ) : C.homology n →ₗ[ℚ] C.X n := (chainCycleIncl C n).comp (chainHomologySection C n)

lemma chainSplitProjection_inclusion (n : ℕ) (x : C.homology n) : chainSplitProjection C n (chainSplitInclusion C n x) = x := by
  change chainClass C n (chainCycleRetract C n (chainHomologySection C n x).1) = x
  rw [chainCycleRetract_apply,chainHomologySection_apply]

set_option backward.isDefEq.respectTransparency false in
lemma chainSplitProjection_boundary (n : ℕ) (x : C.X (n+1)) : chainSplitProjection C n (C.d (n+1) n x) = 0 := by
  change chainClass C n (chainCycleRetract C n (C.d (n+1) n x)) = 0
  exact (chainClass_zero_iff_boundary C n _).mpr ⟨x,(chainCycleRetract_id_of_cycle C n _ (chainBoundary_isCycle C n x)).symm⟩

lemma chainSplitInclusion_boundary (n : ℕ) (x : C.homology (n+1)) : C.d (n+1) n (chainSplitInclusion C (n+1) x) = 0 :=
  LinearMap.mem_ker.mp (chainHomologySection C (n+1) x).2

abbrev chainBoundarySubmodule (n : ℕ) := LinearMap.range (C.d (n+1) n).hom

def chainBoundarySectionRaw (n : ℕ) : chainBoundarySubmodule C n →ₗ[ℚ] C.X (n+1) :=
  ((C.d (n+1) n).hom.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)).choose

lemma chainBoundarySectionRaw_apply (n : ℕ) (x : chainBoundarySubmodule C n) : C.d (n+1) n (chainBoundarySectionRaw C n x) = x.1 :=
  congrArg Subtype.val (LinearMap.congr_fun ((C.d (n+1) n).hom.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)).choose_spec x)

def chainBoundarySection (n : ℕ) : chainBoundarySubmodule C n →ₗ[ℚ] C.X (n+1) :=
  (LinearMap.id - (chainCycleIncl C (n+1)).comp (chainCycleRetract C (n+1))).comp (chainBoundarySectionRaw C n)

lemma chainBoundarySection_apply (n : ℕ) (x : chainBoundarySubmodule C n) : C.d (n+1) n (chainBoundarySection C n x) = x.1 := by
  change C.d (n+1) n (chainBoundarySectionRaw C n x - (chainCycleRetract C (n+1) (chainBoundarySectionRaw C n x)).1) = x.1
  rw [map_sub,chainBoundarySectionRaw_apply]
  have h : C.d (n+1) n (chainCycleRetract C (n+1) (chainBoundarySectionRaw C n x)).1 = 0 := LinearMap.mem_ker.mp (chainCycleRetract C (n+1) _).2
  rw [h,sub_zero]

lemma chainBoundarySection_on_boundary (n : ℕ) (x : C.X (n+1)) :
    chainBoundarySection C n ⟨C.d (n+1) n x,LinearMap.mem_range_self _ x⟩ = x - (chainCycleRetract C (n+1) x).1 := by
  let y : chainBoundarySubmodule C n := ⟨C.d (n+1) n x,LinearMap.mem_range_self _ x⟩
  let a := chainBoundarySectionRaw C n y
  have hd : a - x ∈ chainCycleSubmodule C (n+1) := by
    apply LinearMap.mem_ker.mpr
    change C.d (n+1) n (a-x) = 0
    rw [map_sub,show C.d (n+1) n a = C.d (n+1) n x from chainBoundarySectionRaw_apply C n y,sub_self]
  have hr := chainCycleRetract_id_of_cycle C (n+1) (a-x) hd
  rw [map_sub] at hr
  change (chainCycleRetract C (n+1) a).1 - (chainCycleRetract C (n+1) x).1 = a-x at hr
  change a - (chainCycleRetract C (n+1) a).1 = x - (chainCycleRetract C (n+1) x).1
  calc
    _ = (a-x)+x-(chainCycleRetract C (n+1) a).1 := by abel
    _ = ((chainCycleRetract C (n+1) a).1-(chainCycleRetract C (n+1) x).1)+x-(chainCycleRetract C (n+1) a).1 := by rw [←hr]
    _ = _ := by abel

def chainCycleResidual (n : ℕ) : C.X n →ₗ[ℚ] chainCycleSubmodule C n :=
  chainCycleRetract C n - (chainHomologySection C n).comp (chainSplitProjection C n)

lemma chainCycleResidual_class_zero (n : ℕ) (x : C.X n) : chainClass C n (chainCycleResidual C n x) = 0 := by
  change chainClass C n (chainCycleRetract C n x - chainHomologySection C n (chainSplitProjection C n x)) = 0
  rw [map_sub,chainHomologySection_apply]
  exact sub_self _

def chainBoundaryResidual (n : ℕ) : C.X n →ₗ[ℚ] chainBoundarySubmodule C n :=
  ((chainCycleIncl C n).comp (chainCycleResidual C n)).codRestrict _ (fun x => (chainClass_zero_iff_boundary C n _).mp (chainCycleResidual_class_zero C n x))

def chainSplitHomotopy (n : ℕ) : C.X n →ₗ[ℚ] C.X (n+1) := (chainBoundarySection C n).comp (chainBoundaryResidual C n)

lemma chainSplitHomotopy_boundary (n : ℕ) (x : C.X n) : C.d (n+1) n (chainSplitHomotopy C n x) =
    (chainCycleRetract C n x).1 - chainSplitInclusion C n (chainSplitProjection C n x) := by
  change C.d (n+1) n (chainBoundarySection C n (chainBoundaryResidual C n x)) = _
  rw [chainBoundarySection_apply]
  rfl

lemma chainBoundaryResidual_on_boundary (n : ℕ) (x : C.X (n+1)) :
    chainBoundaryResidual C n (C.d (n+1) n x) = ⟨C.d (n+1) n x,LinearMap.mem_range_self _ x⟩ := by
  apply Subtype.ext
  change (chainCycleRetract C n (C.d (n+1) n x)).1 - chainSplitInclusion C n (chainSplitProjection C n (C.d (n+1) n x)) = C.d (n+1) n x
  rw [chainCycleRetract_id_of_cycle C n _ (chainBoundary_isCycle C n x),chainSplitProjection_boundary,map_zero,sub_zero]

lemma chainSplitHomotopy_on_boundary (n : ℕ) (x : C.X (n+1)) : chainSplitHomotopy C n (C.d (n+1) n x) = x - (chainCycleRetract C (n+1) x).1 := by
  change chainBoundarySection C n (chainBoundaryResidual C n (C.d (n+1) n x)) = _
  rw [chainBoundaryResidual_on_boundary,chainBoundarySection_on_boundary]

lemma chainSplitHomotopy_contract_succ (n : ℕ) (x : C.X (n+1)) :
    C.d (n+2) (n+1) (chainSplitHomotopy C (n+1) x) + chainSplitHomotopy C n (C.d (n+1) n x) = x - chainSplitInclusion C (n+1) (chainSplitProjection C (n+1) x) := by
  rw [chainSplitHomotopy_boundary,chainSplitHomotopy_on_boundary]
  abel

lemma chainSplitHomotopy_contract_zero (x : C.X 0) : C.d 1 0 (chainSplitHomotopy C 0 x) = x - chainSplitInclusion C 0 (chainSplitProjection C 0 x) := by
  rw [chainSplitHomotopy_boundary,chainCycleRetract_id_of_cycle C 0 x]
  apply LinearMap.mem_ker.mpr
  change C.d 0 (0-1) x = 0
  rw [C.shape _ _ (by simp)]
  rfl

end Novikov
