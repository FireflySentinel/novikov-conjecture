module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive

namespace Novikov

universe u v

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasKernels A]
    {ι : Type*} {c : ComplexShape ι} (C : HomologicalComplex A c) (e : C ⟶ C)

def chainIdempotentKernel : HomologicalComplex A c where
  X i := kernel (e.f i)
  d i j := kernel.lift (e.f j) (kernel.ι (e.f i) ≫ C.d i j) (by
    rw [Category.assoc,← e.comm,←Category.assoc,kernel.condition,zero_comp])
  shape i j hij := by
    apply (cancel_mono (kernel.ι (e.f j))).mp
    rw [kernel.lift_ι,zero_comp,C.shape i j hij,comp_zero]
  d_comp_d' i j k _ _ := by
    apply (cancel_mono (kernel.ι (e.f k))).mp
    rw [Category.assoc,kernel.lift_ι,←Category.assoc,kernel.lift_ι,Category.assoc,C.d_comp_d,comp_zero,zero_comp]

def chainIdempotentKernelInclusion : chainIdempotentKernel C e ⟶ C where
  f i := kernel.ι (e.f i)
  comm' i j _ := by
    change kernel.ι (e.f i) ≫ C.d i j = kernel.lift (e.f j) (kernel.ι (e.f i) ≫ C.d i j) _ ≫ kernel.ι (e.f j)
    rw [kernel.lift_ι]

variable (he : e ≫ e=e)

def chainIdempotentKernelRetraction : C ⟶ chainIdempotentKernel C e where
  f i := kernel.lift (e.f i) (𝟙 _-e.f i) (by
    have hh : e.f i ≫ e.f i=e.f i := congrArg (fun f=>f.f i) he
    rw [sub_comp,Category.id_comp,hh,sub_self])
  comm' i j _ := by
    apply (cancel_mono (kernel.ι (e.f j))).mp
    change ((kernel.lift (e.f i) (𝟙 _-e.f i) _) ≫
      kernel.lift (e.f j) (kernel.ι (e.f i) ≫ C.d i j) _) ≫ kernel.ι (e.f j) =
      (C.d i j ≫ kernel.lift (e.f j) (𝟙 _-e.f j) _) ≫ kernel.ι (e.f j)
    rw [Category.assoc,kernel.lift_ι,←Category.assoc,kernel.lift_ι,Category.assoc,kernel.lift_ι]
    rw [sub_comp,comp_sub,Category.id_comp,Category.comp_id,e.comm]

theorem chainIdempotentKernel_incl_ret :
    chainIdempotentKernelInclusion C e ≫ chainIdempotentKernelRetraction C e he = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply (cancel_mono (kernel.ι (e.f i))).mp
  change (kernel.ι (e.f i) ≫ kernel.lift (e.f i) (𝟙 _-e.f i) _) ≫ kernel.ι (e.f i) = 𝟙 _ ≫ kernel.ι (e.f i)
  rw [Category.assoc,kernel.lift_ι,comp_sub,kernel.condition,Category.comp_id,sub_zero,Category.id_comp]

theorem chainIdempotentKernel_ret_incl :
    chainIdempotentKernelRetraction C e he ≫ chainIdempotentKernelInclusion C e=𝟙 _-e := by
  apply HomologicalComplex.Hom.ext
  funext i
  change kernel.lift (e.f i) (𝟙 _-e.f i) _ ≫ kernel.ι (e.f i) = 𝟙 _-e.f i
  rw [kernel.lift_ι]

def chainIdempotentKernelHomotopyEquiv (h : Homotopy e 0) :
    HomotopyEquiv (chainIdempotentKernel C e) C where
  hom := chainIdempotentKernelInclusion C e
  inv := chainIdempotentKernelRetraction C e he
  homotopyHomInvId := Homotopy.ofEq (chainIdempotentKernel_incl_ret C e he)
  homotopyInvHomId := by
    rw [chainIdempotentKernel_ret_incl]
    have hh := h.symm.add (Homotopy.refl (𝟙 C-e))
    simpa only [zero_add,add_sub_cancel] using hh

def chainIdempotentKernelDegreeRetract (i : ι) : Retract ((chainIdempotentKernel C e).X i) (C.X i) where
  i := (chainIdempotentKernelInclusion C e).f i
  r := (chainIdempotentKernelRetraction C e he).f i
  retract := congrArg (fun f=>f.f i) (chainIdempotentKernel_incl_ret C e he)

def chainIdempotentKernelZeroIso (i : ι) (hz : e.f i=0) : (chainIdempotentKernel C e).X i ≅ C.X i where
  hom := (chainIdempotentKernelInclusion C e).f i
  inv := (chainIdempotentKernelRetraction C e he).f i
  hom_inv_id := congrArg (fun f=>f.f i) (chainIdempotentKernel_incl_ret C e he)
  inv_hom_id := by
    have h := congrArg (fun f=>f.f i) (chainIdempotentKernel_ret_incl C e he)
    change _ = 𝟙 _ - e.f i at h
    rw [hz,sub_zero] at h
    exact h

end Novikov
