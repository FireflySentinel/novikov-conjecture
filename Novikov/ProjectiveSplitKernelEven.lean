module

public import Novikov.SplitKernelWitt
public import Novikov.BanachEven

@[expose] public section

noncomputable section

namespace Novikov

open scoped TensorProduct

variable {R S : Type} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

def rationalWittEvenEquiv (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (k : ℤ) :
    RationalWitt R ≃ₗ[ℤ] rationalProjectiveRingL R (2*k) :=
  (rationalWittSymmetricLEquiv R).trans
    ((linearPeriodicityIterate (rationalProjectiveRingL R) (complexRationalRingLPeriodicity R) 0 k).trans
      (linearPeriodicityTransport (rationalProjectiveRingL R) (zero_add _)))

theorem rationalWittEvenEquiv_natural (f : R →⋆ₐ[ℂ] S) (k : ℤ) (x : RationalWitt R) :
    rationalProjectiveRingLMap f.toRingHom (map_star f) (2*k) (rationalWittEvenEquiv R k x)=
      rationalWittEvenEquiv S k (RationalWitt.map (NonUnitalStarRingHom.ofClass f) x) := by
  let m (n : ℤ) : rationalProjectiveRingL R n →ₗ[ℤ] rationalProjectiveRingL S n :=
    rationalProjectiveRingLMap f.toRingHom (map_star f) n
  have hn (n : ℤ) (z : rationalProjectiveRingL R n) :
      m (n+2) (complexRationalRingLPeriodicity R n z)=complexRationalRingLPeriodicity S n (m n z) :=
    DFunLike.congr_fun (complexRationalRingLPeriodicity_natural f n) z
  unfold rationalWittEvenEquiv
  simp only [LinearEquiv.trans_apply]
  change m (2*k) (linearPeriodicityTransport (rationalProjectiveRingL R) (zero_add _)
    (linearPeriodicityIterate (rationalProjectiveRingL R) (complexRationalRingLPeriodicity R) 0 k
       (rationalWittSymmetricLEquiv R x)))=_
  rw [Banach.linearPeriodicityTransport_natural m,
    Banach.linearPeriodicityIterate_natural m _ _ hn]
  have h₀ := DFunLike.congr_fun (rationalWittToSymmetricL_natural f.toRingHom (map_star f)) x
  exact congrArg (fun z => linearPeriodicityTransport (rationalProjectiveRingL S) (zero_add _)
    (linearPeriodicityIterate (rationalProjectiveRingL S) (complexRationalRingLPeriodicity S) 0 k z)) h₀

def splitKernelEvenEquiv (f : R →⋆ₐ[ℂ] S) (s : S →⋆ₐ[ℂ] R) (hs : f.comp s=StarAlgHom.id ℂ S) (k : ℤ) :
    ReducedProjectiveRationalL (LTheory.kernelAlgebra f) (2*k) ≃ₗ[ℤ]
      (rationalProjectiveRingLMap f.toRingHom (map_star f) (2*k)).ker := by
  let C := LTheory.kernelAlgebra f
  let m := RationalWitt.map (NonUnitalStarRingHom.ofClass f)
  let M := rationalProjectiveRingLMap f.toRingHom (map_star f) (2*k)
  let E := rationalWittEvenEquiv R k
  let F := rationalWittEvenEquiv S k
  have h (x : RationalWitt R) : M (E x)=F (m x) := rationalWittEvenEquiv_natural f k x
  let K : m.ker ≃ₗ[ℤ] M.ker := {
    toFun x := ⟨E x.val,by change M (E x.val)=0; rw [h,x.property,map_zero]⟩
    invFun y := ⟨E.symm y.val,by
      change m (E.symm y.val)=0
      apply F.injective
      rw [← h,E.apply_symm_apply,y.property,map_zero]⟩
    left_inv x := Subtype.ext (E.symm_apply_apply x.val)
    right_inv y := Subtype.ext (E.apply_symm_apply y.val)
    map_add' x y := Subtype.ext (map_add E x.val y.val)
    map_smul' r x := Subtype.ext (map_smul E r x.val) }
  exact ((Banach.reducedWittEvenEquiv C k).symm.trans (LTheory.splitKernelWittEquiv f s hs).toIntLinearEquiv).trans K

end Novikov
